import Http1BridgeLinesRefAdvance

/-! # The lines of a section: the window used up

`judge` of `Http1BridgeLinesModel`, when the loop's window is used up, and
the end of `lines` at an LF with no CR before it, against the reference.
Imports no translation. -/

namespace Http1BridgeLinesModel

open Http1Spec Http1Spec.Ref Http1BridgeLinesFacts
open Http1Bridge (fieldByte)

set_option autoImplicit false

/-! ## The reference at a prefix that settles nothing, or on a size -/

/-- The lines the reference reports at octets that a size limit settles, or
that settle nothing, are the lines found: the last one ended within its
limit. -/
theorem linesAt_placed (B : LB) (p : Bytes) (ls : List Bytes) (t : Bytes) (v : Out)
    (h : split p = some (ls, t)) (hv : v = .more ∨ v = .tooLarge)
    (hlast : LastOk B p)
    (hset : verdictAt B p = none ∨ verdictAt B p = some .tooLarge) :
    linesAt B p v = placed B ls := by
  unfold linesAt
  rw [h]
  simp only
  split
  · rcases hv with h1 | h1 <;> cases h1
  · by_cases hc : (t.isEmpty && !ls.isEmpty && started B ls.dropLast) = true
    · rw [ite_t hc]
      simp only [Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true',
        List.isEmpty_eq_false_iff] at hc
      obtain ⟨⟨rfl, hne⟩, hst⟩ := hc
      obtain ⟨ls0, l, rfl⟩ : ∃ ls0 l, ls = ls0 ++ [l] :=
        ⟨ls.dropLast, ls.getLast hne, (List.dropLast_append_getLast hne).symm⟩
      simp only [List.dropLast_concat] at hst ⊢
      have hgl : (ls0 ++ [l]).getLast! = l := by simp
      rcases hv with rfl | rfl <;> simp only [hgl]
      all_goals
        by_cases hl : l = []
        · exfalso
          subst hl
          have hvc : verdictAt B p = closeVerdict B ls0 [] p.length := by
            unfold verdictAt; rw [h]; simp
          rw [hvc] at hset
          unfold closeVerdict at hset
          simp only [hst, ↓reduceIte, List.isEmpty_nil] at hset
          rcases hset with h1 | h1 <;> (split at h1 <;> simp at h1) <;> (split at h1 <;> cases h1)
        · rw [hlast ls0 l h hst hl]; rfl
    · rw [ite_f hc]

theorem size_nil (B : LB) (ls : List Bytes) : size B ls [] = off ls ls.length - sec B ls := by
  unfold size
  have : (([] : Bytes) == [bCR]) = false := rfl
  simp [this]

theorem profile_words (B : LB) (hB : Shape B) (h : B.startLine = true) (hw : B.words = true) :
    B.whole = false := by
  rcases hB.1 with ⟨_, _, h3⟩ | ⟨_, h2, _⟩ | h1
  · exact h3
  · rw [hw] at h2; cases h2
  · rw [h] at h1; cases h1

theorem profile_whole (B : LB) (hB : Shape B) (h : B.startLine = true) (hw : B.words = false) :
    B.whole = true := by
  rcases hB.1 with ⟨_, h2, _⟩ | ⟨_, _, h3⟩ | h1
  · rw [hw] at h2; cases h2
  · exact h3
  · rw [h] at h1; cases h1

/-- Octets that end with a line and settle nothing are within the section's
limit. -/
theorem noDec_closed (B : LB) (hB : Shape B) (p : Bytes) (ls0 : List Bytes) (l : Bytes)
    (h : split p = some (ls0 ++ [l], [])) (hv : closeVerdict B ls0 l p.length = none)
    (hsw : started B (ls0 ++ [l]) = true ∨ B.whole = true) :
    p.length ≤ sec B (ls0 ++ [l]) + B.maxSection := by
  have hoff := split_length _ _ _ h
  simp only [List.length_nil, Nat.add_zero] at hoff
  unfold closeVerdict at hv
  by_cases h0 : started B ls0 = true
  · rw [ite_t h0] at hv
    by_cases hl : l.isEmpty = true
    · rw [ite_t hl] at hv; cases hv
    · rw [ite_f hl] at hv
      by_cases ho : Http1BridgeLinesFacts.lineOver B ls0 l = true
      · rw [ite_t ho] at hv; cases hv
      · rw [ite_f ho] at hv
        by_cases hz : size B (ls0 ++ [l]) [] > B.maxSection
        · rw [ite_t hz] at hv; cases hv
        · rw [size_nil] at hz
          omega
  · have h0' : started B ls0 = false := by simpa using h0
    rw [ite_f h0] at hv
    by_cases h1 : started B (ls0 ++ [l]) = true
    · have hn1 : ¬ (!started B (ls0 ++ [l])) = true := by simp [h1]
      rw [ite_f hn1] at hv
      have hkk : ¬ (l = [] ∧ ls0.length < B.empties) := by
        intro ⟨hl, hlt⟩
        subst hl
        have := (skip_snoc B ls0 h0' hlt).2
        rw [this] at h1; cases h1
      obtain ⟨_, _, _, _, _, hsec2⟩ := start_lines B ls0 l h0' hkk
      obtain ⟨hsl, _, _, _⟩ := not_started_shape B ls0 h0'
      by_cases hwd : B.words = true
      · rw [hsec2, profile_words B hB hsl hwd]
        simp only [Bool.false_eq_true, ↓reduceIte]
        omega
      · rw [ite_f hwd] at hv
        by_cases hz : size B (ls0 ++ [l]) [] > B.maxSection
        · rw [ite_t hz] at hv; cases hv
        · rw [size_nil] at hz
          omega
    · have h1' : started B (ls0 ++ [l]) = false := by simpa using h1
      have hw : B.whole = true := by
        rcases hsw with h2 | h2
        · rw [h1'] at h2; cases h2
        · exact h2
      rw [sec_not_started B _ h1']
      omega

theorem size_one (B : LB) (ls : List Bytes) (x : Http1Spec.Byte) (hx : x ≠ bCR) :
    size B ls [x] = off ls ls.length + 1 - sec B ls := by
  unfold size
  have : ([x] == [bCR]) = false := by simp [hx]
  simp [this]

/-- A limit passed at the last octet read, and the CR of a trailer's empty
line not the reason: the section's size at the window's end is over. -/
theorem case3_noAdj (B : LB) (hB : Shape B) (w : Bytes) (s : MS) (hinv : Inv0 B w s)
    (h3 : first B (w.take s.pos) = some ((w.take s.pos).length, .tooLarge))
    (hsw : s.started = true ∨ B.whole = true) :
    ¬ (B.countsEnd = false ∧ s.phase = .cr ∧ s.line + 1 = s.sect + B.maxSection + 1 ∧
      s.bare = false) := by
  rintro ⟨hce, hcr, hl1, hb⟩
  obtain ⟨hle, habs, _, _, _, _, _⟩ := hinv
  rw [abs_iff] at habs
  obtain ⟨ls, t, hsplit, hp, hl, hph, hlso, _⟩ := habs
  have htl : (w.take s.pos).length = s.pos := by simp; omega
  have hlen := split_length _ _ _ hsplit
  rw [htl] at hl hlen h3
  have hst : s.started = true := by
    rcases hsw with h | h
    · exact h
    · have := hB.2 h; rw [hce] at this; cases this
  have hstl : started B ls = true := by rw [← hlso.2.1]; exact hst
  unfold PhaseOk at hph
  rw [hcr] at hph
  obtain ⟨hlast, _, _, hba⟩ := hph
  rw [hb] at hba
  have ht1 : 1 ≤ t.length := List.length_pos_iff.mpr (by intro h; rw [h] at hlast; cases hlast)
  by_cases h1 : t.length = 1
  · have ht := t_cr t h1 hlast
    subst ht
    have hv := verdict_first B _ _ (by rw [htl]; exact h3)
    rw [verdictAt_open B _ ls [bCR] hsplit (by simp)] at hv
    unfold openVerdict at hv
    rw [hstl] at hv
    simp only [Bool.true_or, ↓reduceIte] at hv
    rw [size_cr B ls s.pos (by simpa using hlen) hce, ← hlso.2.2.1] at hv
    rw [ite_f (by simp at hl; omega)] at hv
    cases hv
  · -- the octet after the line's start passed the limit before
    have hsk := split_take_line _ ls t hsplit 1 ht1
    rw [htl] at hsk
    obtain ⟨y, r, rfl⟩ := List.exists_cons_of_ne_nil (by intro h; rw [h] at ht1; simp at ht1 :
      t ≠ [])
    have hlfn : bLF ∉ y :: r := (split_shape _ _ _ hsplit).2.1
    have hy : y ≠ bLF := fun h => hlfn (by rw [h]; exact List.mem_cons_self ..)
    have hycr : y ≠ bCR := by
      intro h
      have hr : r ≠ [] := by intro hr; rw [hr] at h1; simp at h1
      have : bCR ∈ (y :: r).dropLast := by
        rw [List.dropLast_cons_of_ne_nil hr, h]; exact List.mem_cons_self ..
      simp [this] at hba
    simp only [List.take_succ_cons, List.take_zero] at hsk
    have hv : verdictAt B ((w.take s.pos).take (s.pos - (y :: r).length + 1)) = some .tooLarge := by
      rw [verdictAt_open B _ ls [y] hsk (by simp)]
      unfold openVerdict
      rw [hstl]
      simp only [Bool.true_or, ↓reduceIte]
      rw [size_one B ls y hycr, ← hlso.2.2.1]
      rw [ite_t (by simp at hl hlen; omega)]
    rw [first_some_iff] at h3
    obtain ⟨_, _, _, hnone⟩ := h3
    have := hnone (s.pos - (y :: r).length + 1) (by omega) (by omega)
    rw [this] at hv
    cases hv

theorem sectionOver_eq (B : LB) (s : MS) (e : Nat) :
    sectionOver B s e = decide ((if B.countsEnd = false ∧ s.phase = .cr ∧ s.line + 1 = e ∧
      s.bare = false then e - s.sect - 1 else e - s.sect) > B.maxSection) := by
  unfold sectionOver
  cases B.countsEnd <;> cases s.bare <;> cases s.phase <;> simp

/-- When a head or trailer section's window is used up: its limit was passed
at the last octet read, or the octets ran out within it, or the scanner sits
on a CR at the start of a trailer's line at its limit, which the next octet,
not an LF, puts over. -/
theorem limit_cases (B : LB) (hB : Shape B) (w : Bytes) (s : MS) (hinv : Inv B w s)
    (hsw : s.started = true ∨ B.whole = true) (hge : window B w s ≤ s.pos) :
    (first B (w.take s.pos) = some (s.pos, .tooLarge) ∧
        sectionOver B s (window B w s) = true) ∨
      (s.pos = w.length ∧ NoDec B w w.length ∧ sectionOver B s (window B w s) = false) ∨
      (s.pos < w.length ∧ first B (w.take (s.pos + 1)) = some (s.pos + 1, .tooLarge) ∧
        sectionOver B s (window B w s) = true ∧
        ∃ ls, split (w.take s.pos) = some (ls, [bCR]) ∧
          ∃ x, w[s.pos]? = some x ∧ x ≠ bLF) := by
  have hinv0 := hinv.1
  obtain ⟨hle, habs, hpend, _, _, _, _⟩ := hinv0
  have htl : (w.take s.pos).length = s.pos := by simp; omega
  have he0 := e0_limit B s hsw
  have hwe := window_eq B w s
  rw [he0] at hwe
  have hwl := window_le B w s
  by_cases hlt0 : s.pos < s.sect + B.maxSection + 1
  · -- the octets ran out first
    have hpw : s.pos = w.length := by
      split at hwe <;> omega
    right; left
    refine ⟨hpw, ?_, ?_⟩
    · rcases hpend with hn | ⟨h1, h2, _⟩ | ⟨_, h2, _⟩
      · have hw : w.take s.pos = w := by rw [hpw]; exact List.take_length
        rw [hw] at hn; exact hn
      · exfalso
        rw [abs_iff] at habs
        obtain ⟨ls, t, _, _, _, _, hlso, _⟩ := habs
        rcases hsw with h | h
        · rw [h] at h1; cases h1
        · have hst : started B ls = false := by rw [← hlso.2.1]; exact h1
          obtain ⟨hsl, _, _, _⟩ := not_started_shape B ls hst
          rw [profile_words B hB hsl h2] at h; cases h
      · omega
    · rw [sectionOver_eq]
      simp only [decide_eq_false_iff_not, not_lt]
      split <;> omega
  · rcases hpend with hn | ⟨h1, h2, _⟩ | ⟨_, h2, h3⟩
    · -- nothing settled: a trailer's line that is a CR so far
      rw [abs_iff] at habs
      obtain ⟨ls, t, hsplit, hp, hl, hph, hlso, _⟩ := habs
      have hlen := split_length _ _ _ hsplit
      rw [htl] at hlen hl
      by_cases ht : t = []
      · exfalso
        subst ht
        rcases List.eq_nil_or_concat ls with hls | ⟨ls0, l, hls⟩
        · subst hls; simp [off] at hlen; omega
        · rw [List.concat_eq_append] at hls
          subst hls
          have hv := hn (w.take s.pos).length (by omega) le_rfl
          rw [List.take_length] at hv
          have hvc : verdictAt B (w.take s.pos) = closeVerdict B ls0 l (w.take s.pos).length := by
            unfold verdictAt; rw [hsplit]; simp
          rw [hvc] at hv
          have hsw' : started B (ls0 ++ [l]) = true ∨ B.whole = true := by
            rw [← hlso.2.1]; exact hsw
          have := noDec_closed B hB _ ls0 l hsplit hv hsw'
          rw [htl, ← hlso.2.2.1] at this
          omega
      · have hv := hn (w.take s.pos).length (by rw [htl]; omega) le_rfl
        rw [List.take_length, verdictAt_open B _ ls t hsplit ht] at hv
        unfold openVerdict at hv
        have hsw' : (started B ls || B.whole) = true := by
          rw [← hlso.2.1]; rcases hsw with h | h <;> simp [h]
        rw [ite_t hsw'] at hv
        have hz : ¬ size B ls t > B.maxSection := by
          intro hz; rw [ite_t hz] at hv; cases hv
        unfold size at hz
        rw [← hlso.2.2.1] at hz
        have hadj : (!B.countsEnd && t == [bCR]) = true := by
          by_contra hc
          rw [ite_f hc] at hz
          omega
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hadj
        obtain ⟨hce, rfl⟩ := hadj
        rw [ite_t (by simp [hce])] at hz
        simp only [List.length_singleton] at hlen hl hz
        have hpos : s.pos = s.sect + B.maxSection + 1 := by omega
        have hst : s.started = true := by
          rcases hsw with h | h
          · exact h
          · have := hB.2 h; rw [hce] at this; cases this
        have hlastp : (w.take s.pos).getLast? = some bCR := by
          rw [(split_shape _ _ _ hsplit).1]; simp
        cases hp : s.phase
        · exfalso; unfold PhaseOk at hph; rw [hp] at hph; simp [fieldByte_cr] at hph
        · exfalso; unfold PhaseOk at hph; rw [hp] at hph; simp at hph
        · -- a CR the next octet can make the trailer's end: the octets end there
          unfold PhaseOk at hph; rw [hp] at hph
          have hbare : s.bare = false := by rw [hph.2.2.2]; rfl
          have hme : mayEnd B s = true := by
            unfold mayEnd; rw [hst, hce]; simp; omega
          rw [ite_t ⟨hp, hpos.symm, hme⟩] at hwe
          have hpw : s.pos = w.length := by omega
          right; left
          refine ⟨hpw, ?_, ?_⟩
          · have hw : w.take s.pos = w := by rw [hpw]; exact List.take_length
            have h' : NoDec B (w.take s.pos) (w.take s.pos).length := hn
            rw [hw] at h'
            exact h'
          · rw [sectionOver_eq, ite_t ⟨hce, hp, by omega, hbare⟩]
            simp; omega
        · -- a bare CR: the octet after it puts the trailer over its limit
          obtain ⟨_, x, hx, hxlf, hxcr⟩ := hinv.2 hp hlastp
          have hpw : s.pos < w.length := by
            rcases Nat.lt_or_ge s.pos w.length with h | h
            · exact h
            · rw [List.getElem?_eq_none h] at hx; cases hx
          right; right
          refine ⟨hpw, ?_, ?_, ls, hsplit, x, hx, hxlf⟩
          · rw [take_succ_of w _ x hx]
            rw [first_snoc_none B _ x ((first_none_iff B _).mpr hn),
              verdictAt_other B _ x ls [bCR] hsplit hxlf]
            unfold openVerdict
            rw [ite_t hsw']
            have hsz : size B ls ([bCR] ++ [x]) > B.maxSection := by
              unfold size
              have : ([bCR] ++ [x] == [bCR]) = false := by simp
              rw [this, ← hlso.2.2.1]
              simp; omega
            rw [ite_t hsz, htl]
            rfl
          · have hwe' : window B w s = s.pos := by
              rw [ite_f (by rw [hp]; simp)] at hwe; omega
            rw [hwe', sectionOver_eq, ite_f (by rw [hp]; simp)]
            simp; omega
    · exfalso
      rw [abs_iff] at habs
      obtain ⟨ls, t, _, _, _, _, hlso, _⟩ := habs
      rcases hsw with h | h
      · rw [h] at h1; cases h1
      · have hst : started B ls = false := by rw [← hlso.2.1]; exact h1
        obtain ⟨hsl, _, _, _⟩ := not_started_shape B ls hst
        rw [profile_words B hB hsl h2] at h; cases h
    · -- the limit passed at the last octet read
      left
      rw [htl] at h3
      refine ⟨h3, ?_⟩
      have hna := case3_noAdj B hB w s hinv.1 (by rw [htl]; exact h3) hsw
      have hwe0 : window B w s = s.sect + B.maxSection + 1 := by
        split at hwe
        · rename_i hc; omega
        · omega
      rw [hwe0, sectionOver_eq]
      simp only [decide_eq_true_eq]
      split
      · rename_i hc; exact absurd ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2⟩ hna
      · omega

/-! ## The unfinished line -/

theorem crAt_words (w : Bytes) (u : Nat) (x : MS) : crAt (words w u x) = crAt x := by
  obtain ⟨_, _, _, _, h⟩ := words_fields w u x; rw [h]; rfl

theorem length_words (w : Bytes) (u : Nat) (x : MS) : length (words w u x) = length x := by
  obtain ⟨_, _, _, _, h⟩ := words_fields w u x; rw [h]; rfl

theorem startLength_words (w : Bytes) (u : Nat) (x : MS) :
    startLength (words w u x) = startLength x := by
  obtain ⟨_, _, _, _, h⟩ := words_fields w u x; rw [h]; rfl

theorem phaseOk_words (w : Bytes) (u : Nat) (x : MS) (t : Bytes) :
    PhaseOk t (words w u x) ↔ PhaseOk t x := by
  obtain ⟨_, _, _, _, h⟩ := words_fields w u x; rw [h]; rfl

theorem lsOk_words (B : LB) (ls : List Bytes) (w : Bytes) (u : Nat) (x : MS) :
    LsOk B ls (words w u x) ↔ LsOk B ls x := by
  obtain ⟨_, _, _, _, h⟩ := words_fields w u x; rw [h]; rfl

/-- The unfinished line is the octets from the line's start. -/
theorem t_range (w : Bytes) (p : Nat) (ls : List Bytes) (t : Bytes)
    (h : split (w.take p) = some (ls, t)) (hp : p ≤ w.length) :
    t = range w (p - t.length) p := by
  have hs := (split_shape _ _ _ h).1
  have hlen := congrArg List.length hs
  simp only [List.length_append, List.length_take, Nat.min_eq_left hp] at hlen
  unfold range
  rw [hs, List.drop_append_of_le_length (by omega)]
  rw [show p - t.length = (joinLines ls).length by omega, List.drop_length, List.nil_append]

/-- The scanner's judgement of the unfinished line's length is the
reference's. -/
theorem lineOver_open (B : LB) (w : Bytes) (s : MS) (ls : List Bytes) (t : Bytes)
    (hsplit : split (w.take s.pos) = some (ls, t)) (hle : s.pos ≤ w.length)
    (hl : s.line = s.pos - t.length) (hph : PhaseOk t s) (hpr : s.proper = proper B ls)
    (hpos : s.pos - s.line = t.length) :
    Http1BridgeLinesModel.lineOver B s (length s) (octet w s.line) =
      Http1BridgeLinesFacts.lineOver B ls t := by
  unfold Http1BridgeLinesModel.lineOver Http1BridgeLinesFacts.lineOver
  have hlen : length s = clean t := by
    unfold length clean
    unfold PhaseOk at hph
    cases hp : s.phase <;> rw [hp] at hph <;> simp only
    · have hnc : bCR ∉ t := by
        intro hm
        have := List.all_eq_true.mp hph.1 bCR hm
        rw [fieldByte_cr] at this; cases this
      rw [show t.takeWhile (· != bCR) = beforeCr t from rfl, beforeCr_of_not_mem t hnc]; omega
    · rw [show t.takeWhile (· != bCR) = beforeCr t from rfl, beforeCr_of_not_mem t hph.1]; omega
    · exact hph.2.1
    · exact hph.2.2.1
  rw [hlen, hpr]
  cases t with
  | nil => simp [clean]
  | cons y r =>
    have htr := t_range w s.pos ls (y :: r) hsplit hle
    have hy : w[s.line]? = some y := by
      have : (range w (s.pos - (y :: r).length) s.pos)[0]? = some y := by rw [← htr]; rfl
      rw [range_getElem? w _ _ 0 (by simp at hpos ⊢; omega), Nat.add_zero, ← hl] at this
      exact this
    rw [octet_some w _ y hy, ws_octet]
    simp [startsWs]

/-- A scanner that looked at all the octets, and nothing settles them: ready
for more. -/
theorem ready_of (B : LB) (w : Bytes) (s : MS) (hinv : Inv0 B w s) (hpw : s.pos = w.length)
    (hn : NoDec B w w.length) (hfr : Fresh B w s)
    (hb : s.phase = .bare → w.getLast? ≠ some bCR) : Ready B w s := by
  obtain ⟨_, habs, _, hsp, hi5, hrw, _⟩ := hinv
  have hw : w.take s.pos = w := by rw [hpw]; exact List.take_length
  rw [hw] at habs
  exact ⟨habs, hn, hfr, hb, hsp, hi5, hrw⟩

theorem verdict_none_of_noDec (B : LB) (w : Bytes) (hn : NoDec B w w.length) :
    verdictAt B w = none := by
  cases w with
  | nil =>
    unfold verdictAt
    simp [split_nil, openVerdict, size, open_nil, flaw_nil, off]
  | cons y r =>
    have := hn (y :: r).length (by simp) le_rfl
    simpa using this

/-- A section judged over its limit at `e` has more octets than the limit
past where the section starts. -/
theorem sectionOver_le (B : LB) (s : MS) (e : Nat) (h : sectionOver B s e = true) :
    s.sect + B.maxSection + 1 ≤ e := by
  rw [sectionOver_eq] at h
  simp only [decide_eq_true_eq] at h
  split at h <;> omega

/-- `sectionOver` at the end `e` of the window, with the scanner past it:
the section is past its limit there, and not by a CR alone on its line. -/
theorem sectionOver_halt (B : LB) (s : MS) (e : Nat) (h : sectionOver B s e = true)
    (hge : e ≤ s.pos) :
    s.sect + B.maxSection + 1 ≤ s.pos ∧
      ¬ (B.countsEnd = false ∧ s.phase = .cr ∧ s.line + 1 = s.pos ∧ s.bare = false ∧
        s.sect + B.maxSection + 1 = s.pos) := by
  rw [sectionOver_eq] at h
  simp only [decide_eq_true_eq] at h
  refine ⟨by split at h <;> omega, fun ⟨h1, h2, h3, h4, h5⟩ => ?_⟩
  by_cases he : e = s.pos
  · subst he
    rw [ite_t ⟨h1, h2, h3, h4⟩] at h
    omega
  · split at h <;> omega

/-! ## The window used up -/

/-- What the loop's last turn gives when the window is used up. -/
def Judged (B : LB) (w : Bytes) (s : MS) (r : Out × MS) : Prop :=
  (Final B w r ∧ r.1 ≠ .bareLF ∧ r.2.pos = s.pos) ∨
    (r.1 = .more ∧ first B w = none ∧ Ready B w r.2 ∧ r.2.pos = w.length ∧
      foundOf B r = refRows B w)

/-- `judge` of a head counted whole before its start-line ends, or of a
field section. -/
theorem judge_limit (B : LB) (hB : Shape B) (w : Bytes) (s : MS) (hinv : Inv B w s)
    (hsw : s.started = true ∨ B.whole = true) (hJ : ¬ (s.started = false ∧ B.words = true))
    (hge : window B w s ≤ s.pos) :
    Judged B w s (judge B w s (window B w s)) := by
  have hinv0 := hinv.1
  obtain ⟨hle, habs, _, _, _, _, hlast⟩ := hinv0
  rw [abs_iff] at habs
  obtain ⟨ls, t, hsplit, hp, hl, hph, hlso, _⟩ := habs
  have htl : (w.take s.pos).length = s.pos := by simp; omega
  have hlen := split_length _ _ _ hsplit
  rw [htl] at hl hlen
  have hc : ¬ (!s.started && B.words) = true := by
    intro h; simp at h; exact hJ h
  unfold judge
  rw [ite_f hc]
  -- the three outcomes of `judge` on these octets
  have hres : ∀ r : Out × MS, r.2 = s →
      (r.1 = .tooLarge → (s.sect + B.maxSection + 1 ≤ s.pos ∧
          ¬ (B.countsEnd = false ∧ s.phase = .cr ∧ s.line + 1 = s.pos ∧ s.bare = false ∧
            s.sect + B.maxSection + 1 = s.pos)) ∨
        Http1BridgeLinesModel.lineOver B s (length s) (octet w s.line) = true) →
      ((r.1 = .tooLarge ∧ (first B (w.take s.pos) = some (s.pos, .tooLarge) ∨
          (s.pos < w.length ∧ first B (w.take (s.pos + 1)) = some (s.pos + 1, .tooLarge) ∧
            ∃ ls' u, split (w.take (s.pos + 1)) = some (ls', u) ∧ u ≠ [] ∧ LsOk B ls' s))) ∨
        (s.pos = w.length ∧ NoDec B w w.length ∧
          r.1 = (if started B ls && Http1BridgeLinesFacts.lineOver B ls t then .tooLarge else .more))) →
      Judged B w s r := by
    intro r hr2 hwhy hcase
    obtain ⟨o, s'⟩ := r
    simp only at hr2 hcase hwhy
    rw [hr2]
    have hhalt : Halt B w (o, s) := by
      refine ⟨fun n hn => ?_, fun _ ho => ⟨hinv.1, fun hb hlc => Or.inr (hinv.2 hb hlc).2,
        fun hb => ?_, hwhy⟩⟩
      · rcases hcase with ⟨ho, -⟩ | ⟨-, -, ho⟩
        · rw [ho] at hn; simp at hn
        · rw [ho] at hn; split at hn <;> simp at hn
      · rcases hcase with ⟨ho', -⟩ | ⟨-, -, ho'⟩
        · rw [ho'] at hb; simp at hb
        · rw [ho'] at hb; split at hb <;> simp at hb
    rcases hcase with ⟨ho, hA | ⟨hpw, hf, ls', u, hs', hu, hls'⟩⟩ | ⟨hpw, hn, ho⟩
    · subst ho
      left
      refine ⟨⟨by simp, ?_, fun n hn => by simp at hn, hhalt⟩, by simp, rfl⟩
      rw [refRows_of_first B w _ _ (first_w B w _ _ _ hA), found_eq B ls _ s hlso,
        linesAt_placed B _ ls t _ hsplit (Or.inr rfl) hlast (Or.inr (verdict_first B _ _
          (by rw [htl]; exact hA)))]
    · subst ho
      left
      refine ⟨⟨by simp, ?_, fun n hn => by simp at hn, hhalt⟩, by simp, rfl⟩
      have hlp : (w.take (s.pos + 1)).length = s.pos + 1 := by simp; omega
      rw [refRows_of_first B w _ _ (first_w B w _ _ _ hf), found_eq B ls' _ s hls',
        linesAt_placed B _ ls' _ _ hs' (Or.inr rfl)
          (lastOk_of_open B _ ls' _ hs' hu)
          (Or.inr (verdict_first B _ _ (by rw [hlp]; exact hf)))]
    · have hw : w.take s.pos = w := by rw [hpw]; exact List.take_length
      have hfn : first B w = none := (first_none_iff B w).mpr hn
      have hend : endVerdict B w = (if started B ls && Http1BridgeLinesFacts.lineOver B ls t then
          .tooLarge else .more) := by
        unfold endVerdict; rw [← hw, hsplit]
      have hrr : refRows B w = foundOf B (o, s) := by
        rw [refRows_of_none B w hfn, found_eq B ls _ s hlso, hend, ← ho]
        have hlast' : LastOk B w := by rw [← hw]; exact hlast
        have hsplit' : split w = some (ls, t) := by rw [← hw]; exact hsplit
        rw [linesAt_placed B w ls t _ hsplit' (by rw [ho]; split <;> simp) hlast'
          (Or.inl (verdict_none_of_noDec B w hn))]
      by_cases hm : o = .more
      · subst hm
        right
        refine ⟨rfl, hfn, ?_, hpw, hrr.symm⟩
        apply ready_of B w s hinv.1 hpw hn
        · intro h1 h2; exact absurd ⟨h1, h2⟩ hJ
        · intro hbp hlc
          rw [← hw] at hlc
          have := (hinv.2 hbp hlc).2
          obtain ⟨x, hx, _⟩ := this
          rw [List.getElem?_eq_none (by omega)] at hx; cases hx
      · left
        refine ⟨⟨hm, hrr.symm, fun n hn' => ?_, hhalt⟩, ?_, rfl⟩
        · rw [ho] at hn'; split at hn' <;> simp at hn'
        · rw [ho]; split <;> simp
  have hncr : ¬ (!s.started) = true ↔ s.started = true := by simp
  rcases limit_cases B hB w s hinv hsw hge with ⟨hA, hso⟩ | ⟨hpw, hn, hso⟩ |
    ⟨hpw, hf, hso, ls', hs', x, hx, hxlf⟩
  · by_cases hs : s.started = true
    · rw [ite_f (hncr.mpr hs), ite_t hso]
      exact hres _ rfl (fun _ => Or.inl (sectionOver_halt B s _ hso hge))
        (Or.inl ⟨rfl, Or.inl hA⟩)
    · rw [ite_t (by simpa using hs), ite_t hso]
      exact hres _ rfl (fun _ => Or.inl (sectionOver_halt B s _ hso hge))
        (Or.inl ⟨rfl, Or.inl hA⟩)
  · by_cases hs : s.started = true
    · have hlo := lineOver_open B w s ls t hsplit hle hl hph hlso.2.2.2.1 (by omega)
      rw [ite_f (hncr.mpr hs), ite_f (by simp [hso]), hlo]
      have hstl : started B ls = true := by rw [← hlso.2.1]; exact hs
      split
      · rename_i ho
        exact hres _ rfl (fun _ => Or.inr (by rw [hlo]; exact ho))
          (Or.inr ⟨hpw, hn, by simp [hstl, ho]⟩)
      · rename_i ho
        exact hres _ rfl (fun h => by simp at h) (Or.inr ⟨hpw, hn, by simp [hstl, ho]⟩)
    · have hstl : started B ls = false := by rw [← hlso.2.1]; simpa using hs
      rw [ite_t (by simpa using hs), ite_f (by simp [hso])]
      exact hres _ rfl (fun h => by simp at h) (Or.inr ⟨hpw, hn, by simp [hstl]⟩)
  · have hls' : ls' = ls := by
      rw [hsplit] at hs'; simp only [Option.some.injEq, Prod.mk.injEq] at hs'; exact hs'.1.symm
    subst hls'
    have hsp : split (w.take (s.pos + 1)) = some (ls', [bCR] ++ [x]) := by
      rw [take_succ_of w _ x hx, split_snoc, hs', splitStep_other _ _ _ hxlf]
    have hC : first B (w.take s.pos) = some (s.pos, .tooLarge) ∨
        (s.pos < w.length ∧ first B (w.take (s.pos + 1)) = some (s.pos + 1, .tooLarge) ∧
          ∃ ls' u, split (w.take (s.pos + 1)) = some (ls', u) ∧ u ≠ [] ∧ LsOk B ls' s) :=
      Or.inr ⟨hpw, hf, ls', _, hsp, by simp, hlso⟩
    by_cases hs : s.started = true
    · rw [ite_f (hncr.mpr hs), ite_t hso]
      exact hres _ rfl (fun _ => Or.inl (sectionOver_halt B s _ hso hge))
        (Or.inl ⟨rfl, hC⟩)
    · rw [ite_t (by simpa using hs), ite_t hso]
      exact hres _ rfl (fun _ => Or.inl (sectionOver_halt B s _ hso hge))
        (Or.inl ⟨rfl, hC⟩)

theorem crOk_first (y : Bytes) (line : Nat) : CrOk y line (some (line + (beforeCr y).length)) := by
  simp only [CrOk]
  refine ⟨by omega, ?_, fun h => ?_⟩
  · rw [show line + (beforeCr y).length - line = (beforeCr y).length by omega]
    have : y.take (beforeCr y).length = beforeCr y := by
      unfold beforeCr; exact take_length_takeWhile' _ _
    rw [this]; exact beforeCr_not_mem y
  · rw [show line + (beforeCr y).length - line = (beforeCr y).length by omega] at h ⊢
    by_cases hm : bCR ∈ y
    · exact beforeCr_at y hm
    · rw [beforeCr_of_not_mem y hm] at h; omega

theorem beforeCr_snoc_cr (l : Bytes) : beforeCr (l ++ [bCR]) = beforeCr l := by
  by_cases hm : bCR ∈ l
  · exact beforeCr_append l _ hm
  · rw [beforeCr_cr l hm, beforeCr_of_not_mem l hm]

/-- Where the first CR of the unfinished line is, as `crAt` says. -/
theorem crOk_crAt (t : Bytes) (s : MS) (hph : PhaseOk t s) (y : Bytes) (hy : y <+: t)
    (hyc : s.phase = .cr → y = t.dropLast) (hyb : s.phase = .bare → y = t) :
    CrOk y s.line (crAt s) := by
  unfold PhaseOk at hph
  unfold crAt
  cases hp : s.phase <;> rw [hp] at hph <;> simp only [CrOk]
  · intro hm
    have := List.all_eq_true.mp hph.1 bCR (hy.subset hm)
    rw [fieldByte_cr] at this; cases this
  · exact fun hm => hph.1 (hy.subset hm)
  · obtain ⟨hlast, hfc, _, _⟩ := hph
    obtain ⟨l, rfl⟩ : ∃ l, t = l ++ [bCR] := List.getLast?_eq_some_iff.mp hlast
    rw [hyc hp, List.dropLast_concat, hfc, beforeCr_snoc_cr]
    exact crOk_first l s.line
  · obtain ⟨_, _, hfc, _⟩ := hph
    rw [hyb hp, hfc]
    exact crOk_first t s.line

theorem split_take_some (w : Bytes) (n k : Nat) (x : List Bytes × Bytes)
    (h : split (w.take n) = some x) (hk : k ≤ n) : ∃ y, split (w.take k) = some y := by
  have hpre : w.take n = w.take k ++ (w.take n).drop k := by
    have := List.take_append_drop (i := k) (l := w.take n)
    rw [List.take_take, Nat.min_eq_left hk] at this
    exact this.symm
  rw [hpre] at h
  obtain ⟨a, b, hab⟩ := split_some_of_append _ _ _ _ h
  exact ⟨_, hab⟩

/-- A request-line flaw that settled a prefix: what the reference reports. -/
theorem refRows_start (B : LB) (w : Bytes) (n k : Nat) (f : Flaw) (x : List Bytes × Bytes)
    (hn : split (w.take n) = some x) (hf : first B (w.take n) = some (k, .start f)) :
    refRows B w = (.start f, none, []) := by
  have hk := ((first_some_iff B _ k _).mp hf).2.1
  simp only [List.length_take] at hk
  obtain ⟨y, hy⟩ := split_take_some w n k x hn (by omega)
  rw [refRows_of_first B w _ _ (first_w B w _ _ _ hf), linesAt_start_of_some B _ _ _ hy]
  rfl

theorem take_startLength (t : Bytes) (s : MS)
    (hsl : startLength s = (if s.phase = .cr then t.length - 1 else t.length)) :
    t.take (startLength s) = (if s.phase = .cr then t.dropLast else t) := by
  rw [hsl]
  split
  · rw [List.dropLast_eq_take]
  · exact List.take_length

/-- `judge` of a request-line before it ends: its words. -/
theorem judge_words (B : LB) (hB : Shape B) (w : Bytes) (s : MS) (hinv : Inv B w s)
    (hJ : s.started = false ∧ B.words = true) (hge : window B w s ≤ s.pos) :
    Judged B w s (judge B w s (window B w s)) := by
  obtain ⟨hns, hwd⟩ := hJ
  have hinv0 := hinv.1
  obtain ⟨hle, habs, hpend, hsp2, _, hrw, hlast⟩ := hinv0
  have habs' := habs
  rw [abs_iff] at habs'
  obtain ⟨ls, t, hsplit, hp, hl, hph, hlso, hwo⟩ := habs'
  have htl : (w.take s.pos).length = s.pos := by simp; omega
  have hlen := split_length _ _ _ hsplit
  rw [htl] at hl hlen
  have hstl : started B ls = false := by rw [← hlso.2.1]; exact hns
  obtain ⟨hsl, hskls, _, _⟩ := not_started_shape B ls hstl
  have hwh : B.whole = false := profile_words B hB hsl hwd
  obtain ⟨w1, w2, w3, w4, w5⟩ := hwo hstl hwd
  have hslt : startLength s = (if s.phase = .cr then t.length - 1 else t.length) := by
    by_cases hc : s.phase = .cr <;> simp [startLength, hc] <;> omega
  have hslle : startLength s ≤ t.length := by rw [hslt]; split <;> omega
  have htr := t_range w s.pos ls t hsplit hle
  rw [← hl] at htr
  have hy : range w s.line (s.line + startLength s) = t.take (startLength s) := by
    rw [htr]; exact range_prefix w s.line s.pos _ (by omega)
  have hwu : s.wordsAt ≤ s.line + startLength s := w2
  have hws : WS w s.line s := by
    refine ⟨w1, ?_, ?_, ?_⟩
    · rw [← range_take_eq w _ _ s.pos (by omega)]; exact w3
    · rw [← range_take_eq w _ _ s.pos (by omega)]; exact w4
    · rw [← range_take_eq w _ _ s.pos (by omega)]; exact w5
  have hcr : CrOk (range w s.line (s.line + startLength s)) s.line (crAt s) := by
    rw [hy]
    apply crOk_crAt t s hph _ (List.take_prefix _ _)
    · intro hc; rw [take_startLength t s hslt, ite_t hc]
    · intro hb; rw [take_startLength t s hslt, ite_f (by rw [hb]; decide)]
  have hfl := words_flaw B w (s.line + startLength s) s.line (by omega) s hws hwu (crAt s) hcr
  have hopy : open_ t <+: t.take (startLength s) := by
    rw [take_startLength t s hslt]
    split
    · rename_i hc
      unfold PhaseOk at hph; rw [hc] at hph
      unfold open_; rw [ite_t (by simp [hph.1])]
    · exact open_prefix t
  unfold judge
  rw [ite_t (by simp [hns, hwd])]
  simp only [words_line, crAt_words]
  rw [hfl, hy]
  rcases hpend with hn | ⟨_, _, k, f, hf⟩ | ⟨h1, _, _⟩
  · -- nothing settled: the request-line so far has no flaw
    have hfo : flaw B (open_ t) = none := by
      by_cases ht : t = []
      · rw [ht, open_nil, flaw_nil]
      · have ht1 := List.length_pos_iff.mpr ht
        have hv := hn (w.take s.pos).length (by rw [htl]; omega) le_rfl
        rw [List.take_length, verdictAt_open B _ ls t hsplit ht] at hv
        unfold openVerdict at hv
        rw [hstl, hwh, ite_f (by simp), ite_t hwd] at hv
        cases hfl : flaw B (open_ t) with
        | none => rfl
        | some g => rw [hfl] at hv; cases hv
    have hpw : s.pos = w.length := by
      by_contra hne
      have hwe := window_eq B w s
      have he0 : e0 B s = s.line + B.maxMethod + B.maxTarget + 12 := by
        unfold e0; simp [hns, hwh]
      rw [he0] at hwe
      have hlong : s.line + B.maxMethod + B.maxTarget + 12 ≤ s.pos := by
        split at hwe <;> omega
      have hol : B.maxMethod + B.maxTarget + 11 ≤ (open_ t).length := by
        unfold open_; split <;> (try simp) <;> omega
      exact flaw_long B _ hol hfo
    have hw : w.take s.pos = w := by rw [hpw]; exact List.take_length
    have hnw : NoDec B w w.length := by
      have h' := hn; rw [hw] at h'; exact h'
    have hnb : s.phase = .bare → (w.take s.pos).getLast? ≠ some bCR := by
      intro hb hlc
      obtain ⟨x, hx, _⟩ := (hinv.2 hb hlc).2
      rw [List.getElem?_eq_none (by omega)] at hx; cases hx
    have hyo : t.take (startLength s) = open_ t := by
      rw [take_startLength t s hslt]
      have hph' := hph
      unfold PhaseOk at hph'
      split
      · rename_i hc
        rw [hc] at hph'
        unfold open_; rw [ite_t (by simp [hph'.1])]
      · rename_i hc
        unfold open_
        rw [ite_f]
        intro hlc
        have hlc' : t.getLast? = some bCR := by simpa using hlc
        cases hp' : s.phase <;> rw [hp'] at hph'
        · have := List.all_eq_true.mp hph'.1 bCR (List.mem_of_getLast? hlc')
          rw [fieldByte_cr] at this; cases this
        · exact hph'.1 (List.mem_of_getLast? hlc')
        · exact hc hp'
        · apply hnb hp'
          rw [(split_shape _ _ _ hsplit).1, List.getLast?_append, hlc']
          rfl
    rw [hyo, hfo]
    right
    have hfn : first B w = none := (first_none_iff B w).mpr hnw
    have hsplit' : split w = some (ls, t) := by rw [← hw]; exact hsplit
    obtain ⟨hws', hge', hle', hfull⟩ :=
      words_ws w (s.line + startLength s) s.line (by omega) s hws hwu
    generalize hs' : words w (s.line + startLength s) s = s' at hws' hge' hle' hfull
    have hpos' : s'.pos = s.pos := by rw [← hs']; simp
    have hline' : s'.line = s.line := by rw [← hs']; simp
    have hsl' : startLength s' = startLength s := by rw [← hs']; exact startLength_words _ _ _
    have hph' : PhaseOk t s' := by rw [← hs']; exact (phaseOk_words _ _ _ _).mpr hph
    have hls' : LsOk B ls s' := by rw [← hs']; exact (lsOk_words _ _ _ _ _).mpr hlso
    have hsp' : s'.spaces ≤ 2 := by rw [← hs']; exact words_spaces_le w _ s hsp2
    have hrw' : 3 * s'.rows.length + s'.sect ≤ s'.line := by rw [← hs']; simpa using hrw
    have hst' : s'.started = false := by rw [← hs']; simpa using hns
    have hphase' : s'.phase = s.phase := by rw [← hs']; simp
    refine ⟨rfl, hfn, ?_, by rw [hpos', hpw], ?_⟩
    · have hab : Abs B w s' := by
        rw [abs_iff]
        refine ⟨ls, t, hsplit', by rw [hpos', hpw], by rw [hline', hl, hpw], hph', hls', ?_⟩
        intro _ _
        obtain ⟨v1, v2, v3, v4⟩ := hws'
        simp only [hline', hsl']
        exact ⟨v1, hle', v2, v3, v4⟩
      refine ⟨hab, hnw, ?_, ?_, hsp', fun _ h => absurd (h.symm.trans hwd) Bool.false_ne_true,
        hrw'⟩
      · -- no SP was passed unsearched
        intro _ _ hsp
        rw [hfull hsp]
        have hJ := (split_shape _ _ _ hsplit).1
        have hj : (joinLines ls).length = s.line := by
          have := congrArg List.length hJ; simp at this; omega
        rw [← hw, hJ, List.drop_append, List.drop_eq_nil_of_le (by omega),
          List.nil_append, show s.line + startLength s - (joinLines ls).length = startLength s by
            omega, hslt]
        split
        · rename_i hc
          have hph'' := hph
          unfold PhaseOk at hph''; rw [hc] at hph''
          obtain ⟨l, hl'⟩ := List.getLast?_eq_some_iff.mp hph''.1
          rw [hl']
          simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel,
            List.drop_left', List.mem_singleton]
          decide
        · simp
      · intro hb hlc
        apply hnb (by rw [← hphase']; exact hb)
        rw [hw]; exact hlc
    · rw [found_eq B ls _ _ hls', refRows_of_none B w hfn]
      have hend : endVerdict B w = .more := by
        simp [endVerdict, hsplit', hstl]
      rw [hend, linesAt_placed B w ls t _ hsplit' (Or.inl rfl) (by rw [← hw]; exact hlast)
        (Or.inl (verdict_none_of_noDec B w hnw))]
  · -- a flaw already settled the octets
    have hft := first_start_flaw B _ ls t k f hsplit hstl hf
    rw [flaw_mono B _ _ f hft hopy]
    left
    refine ⟨⟨by simp, ?_, fun n hn => by simp at hn,
      fun n hn => by simp at hn, fun _ ho => by simp at ho⟩, by simp, by simp⟩
    rw [refRows_start B w s.pos k f _ hsplit hf]
    have hrows0 : s.rows = [] := by rw [hlso.2.2.2.2.2, placed_not_started B ls hstl]; rfl
    simp [foundOf, hns, hrows0]
  · rcases h1 with h | h
    · rw [hns] at h; cases h
    · rw [hwh] at h; cases h

/-- `judge`, when the loop's window is used up. -/
theorem judge_ref (B : LB) (hB : Shape B) (w : Bytes) (s : MS) (hinv : Inv B w s)
    (hge : window B w s ≤ s.pos) : Judged B w s (judge B w s (window B w s)) := by
  by_cases hJ : s.started = false ∧ B.words = true
  · exact judge_words B hB w s hinv hJ hge
  · apply judge_limit B hB w s hinv _ hJ hge
    by_cases hs : s.started = true
    · exact Or.inl hs
    · right
      have hs' : s.started = false := by simpa using hs
      have hwd : B.words = false := by
        cases h : B.words
        · rfl
        · exact absurd ⟨hs', h⟩ hJ
      have habs := hinv.1.2.1
      rw [abs_iff] at habs
      obtain ⟨ls, t, _, _, _, _, hlso, _⟩ := habs
      have hstl : started B ls = false := by rw [← hlso.2.1]; exact hs'
      obtain ⟨hsl, _, _, _⟩ := not_started_shape B ls hstl
      exact profile_whole B hB hsl hwd

/-! ## An LF with no CR before it -/

/-- What `lines` does after its loop stops at an LF with no CR before it. -/
def bareEnd (B : LB) (w : Bytes) (s : MS) : Out × MS :=
  if !s.started && B.words then
    match startFlaw B w (words w s.pos s) (words w s.pos s).line s.pos
        (crAt (words w s.pos s)) with
    | some f => (.start f, words w s.pos s)
    | none => (.bareLF, words w s.pos s)
  else if s.started && !B.lfFirst then
    if sectionOver B s (s.pos + 1) then (.bareLFOver, s)
    else if lineOver B s (length s) (octet w s.line) then (.bareLFOver, s)
    else (.bareLF, s)
  else (.bareLF, s)

theorem linesF_eq (B : LB) (w : Bytes) (L n : Nat) (s : MS) :
    linesF B w L n s =
      (match loop B w L n s with
        | (.bareLF, s') => bareEnd B w s'
        | r => r) := by
  unfold linesF
  generalize loop B w L n s = r
  obtain ⟨o, s'⟩ := r
  cases o <;> simp only [bareEnd, words_pos]
  split
  · cases startFlaw B w (words w s'.pos s') (words w s'.pos s').line s'.pos
      (crAt (words w s'.pos s')) <;> rfl
  · rfl

theorem linesAt_bare (B : LB) (p : Bytes) (ls : List Bytes) (t : Bytes) (v : Out)
    (h : split p = some (ls, t)) (ht : t.getLast? ≠ some bCR) :
    linesAt B (p ++ [bLF]) v = placed B ls := by
  unfold linesAt
  rw [split_snoc, h, splitStep_bare _ _ ht]
  simp [h]

/-- At an LF with no CR before it, `lines` settles the section as the
reference does. -/
theorem bare_ref (B : LB) (w : Bytes) (s : MS) (hb : BareAt B w s) :
    Final B w (bareEnd B w s) ∧ (bareEnd B w s).2.pos = s.pos := by
  obtain ⟨hinv0, hopen, hlf, hncr, ls, t, hsplit, hlastt⟩ := hb
  have hinv0c := hinv0
  obtain ⟨hle, habs, _, _, _, _, _⟩ := hinv0
  rw [abs_iff] at habs
  obtain ⟨ls', t', hsplit', hp, hl, hph, hlso, hwo⟩ := habs
  rw [hsplit] at hsplit'
  simp only [Option.some.injEq, Prod.mk.injEq] at hsplit'
  obtain ⟨rfl, rfl⟩ := hsplit'
  have htl : (w.take s.pos).length = s.pos := by simp; omega
  have hlen := split_length _ _ _ hsplit
  rw [htl] at hl hlen
  have hposw : s.pos < w.length := by
    rcases Nat.lt_or_ge s.pos w.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hlf; cases hlf
  have hP : w.take (s.pos + 1) = w.take s.pos ++ [bLF] := take_succ_of w _ _ hlf
  have hvP : verdictAt B (w.take (s.pos + 1)) = some (bareVerdict B ls t) := by
    rw [hP]; exact verdictAt_bare B _ ls t hsplit hlastt
  have hlinesP : ∀ v, linesAt B (w.take (s.pos + 1)) v = placed B ls := by
    intro v; rw [hP]; exact linesAt_bare B _ ls t v hsplit hlastt
  have htr := t_range w s.pos ls t hsplit hle
  rw [← hl] at htr
  -- where the scanner stops, at the LF
  have hbh : ∀ o : Out, (o = .bareLF ∨ o = .bareLFOver) → Halt B w (o, s) := by
    intro o ho
    refine ⟨fun n hn => by rcases ho with rfl | rfl <;> simp at hn, fun _ _ =>
      ⟨hinv0c, fun hb hlc => ?_, fun _ => ⟨hlf, hncr⟩, fun ht => by
        rcases ho with rfl | rfl <;> simp at ht⟩⟩
    exfalso
    have hcrt : bCR ∈ t := by
      unfold PhaseOk at hph; rw [hb] at hph; exact hph.2.1
    have hpos1 : 1 ≤ s.pos := by
      have := List.length_pos_iff.mpr (List.ne_nil_of_mem hcrt); omega
    rw [take_last w _ hpos1 hle, ← last_t w s.pos ls t hsplit hle (List.ne_nil_of_mem hcrt)] at hlc
    exact hlastt hlc
  have hslt : startLength s = s.pos - s.line := by unfold startLength; simp [hncr]
  have hopt : open_ t = t := by
    unfold open_; rw [ite_f (by simpa using hlastt)]
  -- the request-line's words, when it is not read
  have hwf : s.started = false → B.words = true →
      startFlaw B w (words w s.pos s) (words w s.pos s).line s.pos (crAt (words w s.pos s)) =
        flaw B t := by
    intro hns hwd
    have hstl : started B ls = false := by rw [← hlso.2.1]; exact hns
    obtain ⟨w1, w2, w3, w4, w5⟩ := hwo hstl hwd
    have hws : WS w s.line s := by
      refine ⟨w1, ?_, ?_, ?_⟩
      · rw [← range_take_eq w _ _ s.pos (by rw [hslt] at w2; omega)]; exact w3
      · rw [← range_take_eq w _ _ s.pos (by rw [hslt] at w2; omega)]; exact w4
      · rw [← range_take_eq w _ _ s.pos (by rw [hslt] at w2; omega)]; exact w5
    rw [words_line, crAt_words]
    have hcr : CrOk (range w s.line s.pos) s.line (crAt s) := by
      rw [← htr]
      exact crOk_crAt t s hph t (List.prefix_refl _) (fun h => absurd h hncr) (fun _ => rfl)
    rw [words_flaw B w s.pos s.line (by omega) s hws (by rw [hslt] at w2; omega) (crAt s) hcr,
      ← htr]
  have hrows0 : s.started = false → s.rows = [] := by
    intro hns
    rw [hlso.2.2.2.2.2, placed_not_started B ls (by rw [← hlso.2.1]; exact hns)]; rfl
  rcases hopen with hn | ⟨hns, hwd, k, f, hf⟩
  · -- the LF settles the section
    have hf := first_snoc_none B _ bLF ((first_none_iff B _).mpr hn)
    rw [← hP, hvP, htl] at hf
    have hrr : refRows B w = (bareVerdict B ls t, (placed B ls).1.map (fun p => rowM p.1 p.2),
        (placed B ls).2.map (fun p => rowM p.1 p.2)) := by
      rw [refRows_of_first B w _ _ (first_w B w _ _ _ (by simpa using hf)), hlinesP]
    unfold bareVerdict at hrr
    unfold bareEnd
    by_cases hJ : s.started = false ∧ B.words = true
    · obtain ⟨hns, hwd⟩ := hJ
      have hstl : started B ls = false := by rw [← hlso.2.1]; exact hns
      obtain ⟨hsl, _, _, _⟩ := not_started_shape B ls hstl
      rw [ite_t (by simp [hns, hwd]), hwf hns hwd]
      rw [ite_t (by simp [hsl, hwd, hstl])] at hrr
      cases hfl : flaw B t with
      | none =>
        refine ⟨⟨by simp, ?_, fun n hn => by simp at hn,
          fun n hn => by simp at hn, fun hst _ => by simp [hns] at hst⟩, by simp⟩
        rw [hrr, found_eq B ls _ _ ((lsOk_words _ _ _ _ _).mpr hlso)]
        simp [hfl]
      | some g =>
        refine ⟨⟨by simp, ?_, fun n hn => by simp at hn,
          fun n hn => by simp at hn, fun _ ho => by simp at ho⟩, by simp⟩
        rw [hrr, found_eq B ls _ _ ((lsOk_words _ _ _ _ _).mpr hlso)]
        simp [hfl]
    · have hc : ¬ (!s.started && B.words) = true := by simpa using hJ
      rw [ite_f hc]
      have hc2 : ¬ (B.startLine && B.words && !started B ls) = true := by
        rw [← hlso.2.1]; simp only [Bool.and_eq_true, Bool.not_eq_true']
        intro ⟨⟨_, h2⟩, h3⟩; exact hJ ⟨h3, h2⟩
      rw [ite_f hc2] at hrr
      by_cases hs2 : (s.started && !B.lfFirst) = true
      · rw [ite_t hs2]
        have hs2' : (started B ls && !B.lfFirst) = true := by rw [← hlso.2.1]; exact hs2
        have hso : sectionOver B s (s.pos + 1) =
            decide (off ls ls.length + t.length + 1 - sec B ls > B.maxSection) := by
          rw [sectionOver_eq, ite_f (by intro h; exact hncr h.2.1), ← hlso.2.2.1]
          congr 2; omega
        have hlo := lineOver_open B w s ls t hsplit hle hl hph hlso.2.2.2.1 (by omega)
        rw [hso, hlo]
        have key : ∀ (o : Out), o = (if (started B ls && !B.lfFirst &&
            (decide (off ls ls.length + t.length + 1 - sec B ls > B.maxSection) ||
              Http1BridgeLinesFacts.lineOver B ls t)) = true then .bareLFOver else .bareLF) →
            Final B w (o, s) ∧ (o, s).2.pos = s.pos := by
          intro o ho
          refine ⟨⟨by rw [ho]; split <;> simp, ?_, fun n hn => by rw [ho] at hn; split at hn <;>
            simp at hn, hbh o (by rw [ho]; split <;> simp)⟩, rfl⟩
          rw [hrr, found_eq B ls _ _ hlso, ← ho]
        split
        · rename_i h1; exact key _ (by simp [hs2', h1])
        · rename_i h1
          split
          · rename_i h2; exact key _ (by simp [hs2', h1, h2])
          · rename_i h2; exact key _ (by simp [hs2', h1, h2])
      · rw [ite_f hs2]
        have hs2' : ¬ (started B ls && !B.lfFirst) = true := by rw [← hlso.2.1]; exact hs2
        refine ⟨⟨by simp, ?_, fun n hn => by simp at hn, hbh _ (Or.inl rfl)⟩, rfl⟩
        rw [hrr, found_eq B ls _ _ hlso]
        rw [ite_f (by rw [Bool.and_eq_true]; exact fun h => hs2' h.1)]
  · -- a flaw settled the octets before
    have hft := first_start_flaw B _ ls t k f hsplit (by rw [← hlso.2.1]; exact hns) hf
    rw [hopt] at hft
    unfold bareEnd
    rw [ite_t (by simp [hns, hwd]), hwf hns hwd, hft]
    refine ⟨⟨by simp, ?_, fun n hn => by simp at hn,
      fun n hn => by simp at hn, fun _ ho => by simp at ho⟩, by simp⟩
    rw [refRows_start B w s.pos k f _ hsplit hf]
    simp [foundOf, hns, hrows0 hns]

end Http1BridgeLinesModel
