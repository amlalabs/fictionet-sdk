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


end Http1BridgeLinesModel
