import Http1BridgeLinesRefClose

/-! # The lines of a section: the scanner's loop

The steps of `Http1BridgeLinesModel`'s loop inside a line (`stop`,
`advance`), its judgement when its window is used up (`judge`), and the loop
itself, against the reference. Imports no translation. -/

namespace Http1BridgeLinesModel

open Http1Spec Http1Spec.Ref Http1BridgeLinesFacts
open Http1Bridge (fieldByte)

set_option autoImplicit false

/-! ## One octet, or none, inside a line -/

/-- `PhaseOk` reads the phase and the line's flags, not where the scan is. -/
theorem phaseOk_pos (t : Bytes) (s : MS) (p : Nat) : PhaseOk t { s with pos := p } ↔ PhaseOk t s :=
  Iff.rfl

theorem inv0_other (B : LB) (w : Bytes) (s s' : MS) (x : Http1Spec.Byte)
    (hinv : Inv0 B w s) (hopen : Open B (w.take s.pos) s) (hw : w[s.pos]? = some x)
    (hx : x ≠ bLF) (hpos : s'.pos = s.pos + 1) (hline : s'.line = s.line)
    (hls : ∀ ls, LsOk B ls s → LsOk B ls s')
    (hst : s'.started = s.started) (hsect : s'.sect = s.sect) (hrows : s'.rows = s.rows)
    (hwa : s'.wordsAt = s.wordsAt) (hsp : s'.spaces = s.spaces) (hf1 : s'.firstSp = s.firstSp)
    (hf2 : s'.secondSp = s.secondSp) (hsl : startLength s ≤ startLength s')
    (hph : ∀ ls t, split (w.take s.pos) = some (ls, t) → PhaseOk t s → PhaseOk (t ++ [x]) s') :
    Inv0 B w s' := by
  obtain ⟨hle, habs, hpend, hsp2, hi5, hrw, hlast⟩ := hinv
  have hlt : s.pos < w.length := by
    rcases Nat.lt_or_ge s.pos w.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hw; cases hw
  have htk : w.take s'.pos = w.take s.pos ++ [x] := by rw [hpos]; exact take_succ_of w _ x hw
  have habs' := habs
  rw [abs_iff] at habs'
  obtain ⟨ls, t, hsplit, _, _, hph0, hlso, _⟩ := habs'
  refine ⟨by omega, ?_, ?_, by omega, ?_, ?_, ?_⟩
  · rw [htk]
    exact abs_other B _ ls t s s' x hsplit hx habs hpos hline (hls ls) hwa hsp hf1 hf2 hsl
      (hph ls t hsplit hph0)
  · rw [htk]
    exact pending_other B _ ls t s s' x hsplit hx hlso.2.1 hlso.2.2.1 hst hsect hopen
  · intro h1 h2
    rw [hwa, hline]
    exact hi5 (by rw [← hst]; exact h1) h2
  · rw [hrows, hsect, hline]; exact hrw
  · rw [htk]
    apply lastOk_of_open B _ ls (t ++ [x])
    · rw [split_snoc, hsplit, splitStep_other _ _ _ hx]
    · simp

theorem inv0_same (B : LB) (w : Bytes) (s s' : MS)
    (hinv : Inv0 B w s) (hpos : s'.pos = s.pos) (hline : s'.line = s.line)
    (hls : ∀ ls, LsOk B ls s → LsOk B ls s')
    (hst : s'.started = s.started) (hsect : s'.sect = s.sect) (hrows : s'.rows = s.rows)
    (hwa : s'.wordsAt = s.wordsAt) (hsp : s'.spaces = s.spaces) (hf1 : s'.firstSp = s.firstSp)
    (hf2 : s'.secondSp = s.secondSp)
    (hsl : s.started = false → B.words = true → s.wordsAt ≤ s.line + startLength s')
    (hph : ∀ ls t, split (w.take s.pos) = some (ls, t) → PhaseOk t s → PhaseOk t s') :
    Inv0 B w s' := by
  obtain ⟨hle, habs, hpend, hsp2, hi5, hrw, hlast⟩ := hinv
  have habs' := habs
  rw [abs_iff] at habs'
  obtain ⟨ls, t, hsplit, _, _, hph0, hlso, _⟩ := habs'
  refine ⟨by omega, ?_, ?_, by omega, ?_, ?_, ?_⟩
  · rw [hpos]
    exact abs_same B _ ls t s s' hsplit habs hpos hline (hls ls) hwa hsp hf1 hf2
      (fun h1 h2 => hsl (by rw [hlso.2.1]; exact h1) h2) (hph ls t hsplit hph0)
  · rw [hpos]
    unfold Pending at hpend ⊢
    rw [hst, hsect]
    exact hpend
  · intro h1 h2
    rw [hwa, hline]
    exact hi5 (by rw [← hst]; exact h1) h2
  · rw [hrows, hsect, hline]; exact hrw
  · rw [hpos]; exact hlast

/-- A run of octets of a class with no LF in it, read in a phase it leaves
as it is. -/
theorem inv0_run (B : LB) (w : Bytes) (pr : Http1Spec.Byte → Bool)
    (hpr : ∀ x, pr x = true → x ≠ bLF) (s : MS) (hcr : s.phase ≠ .cr)
    (hph : ∀ x t, pr x = true → PhaseOk t s → PhaseOk (t ++ [x]) s) :
    ∀ r : Nat, (∀ j < r, ∃ x, w[s.pos + j]? = some x ∧ pr x = true) →
      (∀ j < r, Inv0 B w { s with pos := s.pos + j } →
        Open B (w.take (s.pos + j)) { s with pos := s.pos + j }) →
      Inv0 B w s → Inv0 B w { s with pos := s.pos + r } := by
  intro r
  induction r with
  | zero => intro _ _ h; simpa using h
  | succ r ih =>
    intro hrun hopen hinv
    have h0 := ih (fun j hj => hrun j (by omega)) (fun j hj => hopen j (by omega)) hinv
    obtain ⟨x, hx, hpx⟩ := hrun r (by omega)
    have hsl : ∀ p : Nat, startLength { s with pos := p } = p - s.line := by
      intro p; unfold startLength; simp [hcr]
    apply inv0_other B w { s with pos := s.pos + r } { s with pos := s.pos + (r + 1) } x h0
      (hopen r (by omega) h0) hx (hpr x hpx) (by simp; omega) rfl (fun _ h => h) rfl rfl rfl rfl
      rfl rfl rfl
    · rw [hsl, hsl]; omega
    · intro ls t _ h
      exact hph x t hpx h

/-! ## The window -/

/-- Where the window ends before the one octet more after a CR. -/
def e0 (B : LB) (s : MS) : Nat :=
  if s.started || B.whole then s.sect + B.maxSection + 1
  else s.line + B.maxMethod + B.maxTarget + 12

theorem window_eq (B : LB) (w : Bytes) (s : MS) :
    window B w s = min (if s.phase = .cr ∧ e0 B s = s.pos ∧ mayEnd B s = true then e0 B s + 1
      else e0 B s) w.length := by
  unfold window e0
  split <;> split <;> simp_all <;> rename_i h <;>
    rw [ite_f (fun hc => by rw [h hc.1 hc.2.1] at hc; exact absurd hc.2.2 (by simp))]

theorem e0_limit (B : LB) (s : MS) (h : s.started = true ∨ B.whole = true) :
    e0 B s = s.sect + B.maxSection + 1 := by
  unfold e0
  rcases h with h | h <;> simp [h]

/-! ## Facts of the reference used by the loop -/

theorem verdictAt_open (B : LB) (p : Bytes) (ls : List Bytes) (t : Bytes)
    (h : split p = some (ls, t)) (ht : t ≠ []) : verdictAt B p = openVerdict B ls t := by
  unfold verdictAt
  rw [h]
  have : t.isEmpty = false := by cases t <;> simp_all
  simp [this]

/-- The prefixes of octets that end inside their unfinished line. -/
theorem split_take_line : ∀ (p : Bytes) (ls : List Bytes) (t : Bytes), split p = some (ls, t) →
    ∀ j, j ≤ t.length → split (p.take (p.length - t.length + j)) = some (ls, t.take j) := by
  intro p
  induction p using snoc_ind with
  | h0 =>
    intro ls t h j hj
    simp [split_nil] at h
    obtain ⟨rfl, rfl⟩ := h
    simp at hj; subst hj
    simp [split_nil]
  | h1 p x ih =>
    intro ls t h j hj
    obtain ⟨ls0, t0, h0⟩ := split_some_of_append p [x] ls t h
    have hlen0 := split_length p ls0 t0 h0
    rw [split_snoc, h0] at h
    by_cases hx : x = bLF
    · subst hx
      by_cases hc : t0.getLast? = some bCR
      · rw [splitStep_crlf _ _ hc] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp at hj; subst hj
        simp only [List.length_nil, Nat.sub_zero, Nat.add_zero, List.take_length, List.take_zero]
        rw [split_snoc, h0, splitStep_crlf _ _ hc]
      · rw [splitStep_bare _ _ hc] at h; cases h
    · rw [splitStep_other _ _ _ hx] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [List.length_append, List.length_singleton] at hj ⊢
      by_cases hjj : j = t0.length + 1
      · subst hjj
        rw [show p.length + 1 - (t0.length + 1) + (t0.length + 1) = (p ++ [x]).length by simp; omega,
          List.take_length, List.take_of_length_le (by simp), split_snoc, h0,
          splitStep_other _ _ _ hx]
      · have hj' : j ≤ t0.length := by omega
        rw [show p.length + 1 - (t0.length + 1) + j = p.length - t0.length + j by omega,
          List.take_append_of_le_length (by omega), ih ls0 t0 h0 j hj',
          List.take_append_of_le_length hj']

theorem size_open (B : LB) (ls : List Bytes) (t : Bytes) (n : Nat)
    (hn : n = off ls ls.length + t.length) :
    size B ls t = n - sec B ls - (if !B.countsEnd && t == [bCR] then 1 else 0) := by
  unfold size; rw [hn]

theorem verdict_first (B : LB) (q : Bytes) (v : Out) (h : first B q = some (q.length, v)) :
    verdictAt B q = some v := by
  rw [first_some_iff] at h
  obtain ⟨_, _, hv, _⟩ := h
  simpa using hv

theorem t_cr (t : Bytes) (h1 : t.length = 1) (h2 : t.getLast? = some bCR) : t = [bCR] := by
  match t, h1, h2 with
  | [y], _, h => simp at h; rw [h]

/-- A CR alone at the start of a field line of a trailer section is not
counted: the octets up to it are within the limit when they reach it. -/
theorem size_cr (B : LB) (ls : List Bytes) (n : Nat) (hn : n = off ls ls.length + 1)
    (hce : B.countsEnd = false) : size B ls [bCR] = n - sec B ls - 1 := by
  unfold size; rw [hce]; simp; omega

/-- While octets are left in its window, the scanner may read on: what is
pending settles nothing but a request-line flaw. -/
theorem open_of_lt_window (B : LB) (w : Bytes) (s : MS) (hinv : Inv0 B w s)
    (hlt : s.pos < window B w s) : Open B (w.take s.pos) s := by
  obtain ⟨hle, habs, hpend, -, -, -, -⟩ := hinv
  rcases hpend with hn | h2 | ⟨h1, h2, h3⟩
  · exact Or.inl hn
  · exact Or.inr h2
  · exfalso
    rw [window_eq, e0_limit B s h1] at hlt
    split at hlt
    · rename_i hc
      obtain ⟨hcr, hep, hme⟩ := hc
      unfold mayEnd at hme
      rw [abs_iff] at habs
      obtain ⟨ls, t, hsplit, hp, hl, hph, hlso, _⟩ := habs
      have hlen : (w.take s.pos).length = s.pos := by simp; omega
      cases hs : s.started
      · have hw : B.whole = true := by
          rcases h1 with h | h
          · rw [hs] at h; cases h
          · exact h
        rw [hs, hw] at hme; simp at hme
      · rw [hs] at hme
        have hce : B.countsEnd = false := by
          cases hc : B.countsEnd
          · rfl
          · rw [hc] at hme; simp at hme
        have hlp : s.line + 1 = s.pos := by rw [hce] at hme; simpa using hme
        unfold PhaseOk at hph; rw [hcr] at hph
        obtain ⟨hlast, _, _, _⟩ := hph
        have hoff := split_length _ _ _ hsplit
        rw [hlen] at hoff hl
        have ht : t = [bCR] := t_cr t (by omega) hlast
        subst ht
        have hv := verdict_first B _ _ h3
        rw [verdictAt_open B _ ls [bCR] hsplit (by simp)] at hv
        unfold openVerdict at hv
        rw [← hlso.2.1, hs] at hv
        simp only [Bool.true_or, ↓reduceIte] at hv
        have hsz := size_cr B ls s.pos (by simpa using hoff) hce
        rw [hsz, ← hlso.2.2.1] at hv
        rw [ite_f (by omega)] at hv
        cases hv
    · have : (w.take s.pos).length = s.pos := by simp; omega
      omega

/-! ## The octet that ends a run -/

/-- What the loop has still to do: octets to read, and a CR's phase to leave. -/
def muM (w : Bytes) (s : MS) : Nat := 2 * (w.length - s.pos) + (if s.phase = .cr then 1 else 0)

/-- The scanner at an LF with no CR before it. -/
def BareAt (B : LB) (w : Bytes) (s : MS) : Prop :=
  Inv0 B w s ∧ Open B (w.take s.pos) s ∧ w[s.pos]? = some bLF ∧ s.phase ≠ .cr ∧
    ∃ ls t, split (w.take s.pos) = some (ls, t) ∧ t.getLast? ≠ some bCR

theorem octet_eq_of (w : Bytes) (i : Nat) (hi : i < w.length) :
    ∃ x, w[i]? = some x ∧ octet w i = x.toNat :=
  ⟨w[i], List.getElem?_eq_getElem hi, by simp [octet, List.getElem?_eq_getElem hi]⟩

theorem toNat_13 (x : Http1Spec.Byte) : x.toNat = 13 ↔ x = bCR := by
  constructor
  · intro h; revert x; decide
  · intro h; subst h; rfl

theorem toNat_10 (x : Http1Spec.Byte) : x.toNat = 10 ↔ x = bLF := by
  constructor
  · intro h; revert x; decide
  · intro h; subst h; rfl

theorem noCr_of_phase (t : Bytes) (s : MS) (hp : s.phase = .plain ∨ s.phase = .control)
    (h : PhaseOk t s) : bCR ∉ t ∧ s.bare = false := by
  unfold PhaseOk at h
  rcases hp with hp | hp <;> rw [hp] at h
  · refine ⟨fun hm => ?_, h.2.2⟩
    have := List.all_eq_true.mp h.1 bCR hm
    rw [fieldByte_cr] at this; cases this
  · exact ⟨h.1, h.2.2.2⟩

/-- `stop`: the octet after a run in the plain or control phase. -/
theorem stop_ref (B : LB) (w : Bytes) (s : MS) (hinv : Inv0 B w s)
    (hph : s.phase = .plain ∨ s.phase = .control) (hpe : s.pos ≤ window B w s)
    (hfx : s.pos < window B w s → ∀ x, w[s.pos]? = some x → x ≠ bCR → x ≠ bLF →
      fieldByte x = false ∨ s.phase = .control) :
    ((stop w s (window B w s)).1 = .more ∧ Inv B w (stop w s (window B w s)).2 ∧
        s.pos ≤ (stop w s (window B w s)).2.pos ∧
        muM w (stop w s (window B w s)).2 ≤ muM w s ∧
        (s.pos < window B w s → muM w (stop w s (window B w s)).2 < muM w s)) ∨
      ((stop w s (window B w s)).1 = .bareLF ∧ BareAt B w (stop w s (window B w s)).2 ∧
        (stop w s (window B w s)).2.pos = s.pos) := by
  have hncr : s.phase ≠ .cr := by rcases hph with h | h <;> rw [h] <;> decide
  have hnb : s.phase ≠ .bare := by rcases hph with h | h <;> rw [h] <;> decide
  unfold stop
  by_cases hge : s.pos ≥ window B w s
  · rw [ite_t hge]
    left
    exact ⟨rfl, ⟨hinv, fun h => absurd h hnb⟩, le_refl _, le_refl _, fun h => absurd hge (by omega)⟩
  · rw [ite_f hge]
    have hlt : s.pos < w.length := by
      have := window_eq B w s; omega
    have hopen := open_of_lt_window B w s hinv (by omega)
    obtain ⟨x, hx, hox⟩ := octet_eq_of w s.pos hlt
    have hinv' := hinv
    obtain ⟨_, habs, _, _, _, _, _⟩ := hinv'
    rw [abs_iff] at habs
    obtain ⟨ls, t, hsplit, hp, hl, hph0, hlso, _⟩ := habs
    obtain ⟨hnocr, hbare⟩ := noCr_of_phase t s hph hph0
    simp only [hox]
    by_cases h13 : x.toNat = 13
    · rw [ite_t h13]
      have hxcr : x = bCR := (toNat_13 x).mp h13
      subst hxcr
      left
      refine ⟨rfl, ⟨?_, fun h => by simp at h⟩, by simp, ?_, fun _ => ?_⟩
      · refine inv0_other B w s _ bCR hinv hopen hx (by decide) rfl rfl (fun _ h => h) rfl rfl rfl
          rfl rfl rfl rfl ?_ ?_
        · unfold startLength; simp [hncr]; omega
        · intro ls' t' hs' hp'
          rw [hsplit] at hs'
          simp only [Option.some.injEq, Prod.mk.injEq] at hs'
          obtain ⟨-, rfl⟩ := hs'
          have hlen := split_length _ _ _ hsplit
          have htl : (w.take s.pos).length = s.pos := by simp; omega
          unfold PhaseOk at hp' ⊢
          simp only
          refine ⟨by simp, ?_, ?_, ?_⟩
          · rw [beforeCr_cr _ hnocr]; rw [htl] at hl; omega
          · rw [beforeCr_cr _ hnocr]
            rcases hph with h | h <;> rw [h] at hp' <;> simp only at hp'
            · rw [hp'.2.1, hp'.1]; rfl
            · rw [hp'.2.2.1, hp'.2.1]; rfl
          · simp only [List.dropLast_concat]; rw [hbare]; simpa using hnocr
      · unfold muM; simp [hncr]; omega
      · unfold muM; simp [hncr]; omega
    · rw [ite_f h13]
      by_cases h10 : x.toNat = 10
      · rw [ite_t h10]
        have hxlf : x = bLF := (toNat_10 x).mp h10
        subst hxlf
        right
        refine ⟨rfl, ⟨hinv, hopen, hx, hncr, ls, t, hsplit, ?_⟩, rfl⟩
        intro hl'
        exact hnocr (List.mem_of_getLast? hl')
      · rw [ite_f h10]
        have hxcr : x ≠ bCR := fun h => h13 ((toNat_13 x).mpr h)
        have hxlf : x ≠ bLF := fun h => h10 ((toNat_10 x).mpr h)
        left
        refine ⟨rfl, ⟨?_, fun h => by simp at h⟩, by simp, ?_, fun _ => ?_⟩
        · refine inv0_other B w s _ x hinv hopen hx hxlf rfl rfl (fun _ h => h) rfl rfl rfl
            rfl rfl rfl rfl ?_ ?_
          · unfold startLength; simp [hncr]; omega
          · intro ls' t' hs' hp'
            rw [hsplit] at hs'
            simp only [Option.some.injEq, Prod.mk.injEq] at hs'
            obtain ⟨-, rfl⟩ := hs'
            unfold PhaseOk
            simp only
            have hn2 : bCR ∉ t ++ [x] := by
              simp only [List.mem_append, List.mem_singleton, not_or]
              exact ⟨hnocr, fun h => hxcr h.symm⟩
            refine ⟨hn2, ?_, trivial, hbare⟩
            rcases hfx (by omega) x hx hxcr hxlf with hf | hc
            · simp [hf]
            · unfold PhaseOk at hp'; rw [hc] at hp'; simp [hp'.2.1]
        · unfold muM; simp [hncr]; omega
        · unfold muM; simp [hncr]; omega

/-! ## Runs, the window, and the line that ends -/

theorem lead_mem (p : Http1Spec.Byte → Bool) (w : Bytes) (a e j : Nat) (he : e ≤ w.length)
    (hj : j < lead p (range w a e)) : ∃ x, w[a + j]? = some x ∧ p x = true := by
  have hle := lead_le' p (range w a e)
  rw [range_length' w a e he] at hle
  have hr := range_lead p w a e (by omega)
  have hlt : j < (range w a (a + lead p (range w a e))).length := by
    rw [range_length' w _ _ (by omega)]; omega
  refine ⟨(range w a (a + lead p (range w a e)))[j]'hlt, ?_, ?_⟩
  · rw [← range_getElem? w a (a + lead p (range w a e)) j (by omega)]
    exact List.getElem?_eq_getElem hlt
  · have hm : (range w a (a + lead p (range w a e)))[j] ∈ (range w a e).takeWhile p := by
      rw [← hr]; exact List.getElem_mem hlt
    exact mem_takeWhile_imp' hm

theorem lead_bound (p : Http1Spec.Byte → Bool) (w : Bytes) (a e : Nat) (he : e ≤ w.length)
    (hae : a ≤ e) : a + lead p (range w a e) ≤ e := by
  have hle := lead_le' p (range w a e)
  rw [range_length' w a e he] at hle
  omega

theorem window_le (B : LB) (w : Bytes) (s : MS) : window B w s ≤ w.length := by
  rw [window_eq]; omega

theorem window_pos (B : LB) (w : Bytes) (s : MS) (hc : s.phase ≠ .cr) (p : Nat) :
    window B w { s with pos := p } = window B w s := by
  rw [window_eq, window_eq]
  have : e0 B { s with pos := p } = e0 B s := rfl
  rw [this]
  simp [hc]

theorem window_ncr (B : LB) (w : Bytes) (s : MS) (hc : s.phase ≠ .cr) :
    window B w s = min (e0 B s) w.length := by
  rw [window_eq]; simp [hc]

/-- The last octet of the unfinished line, when it has one, is the last
octet looked at. -/
theorem last_t (w : Bytes) (p : Nat) (ls : List Bytes) (t : Bytes)
    (h : split (w.take p) = some (ls, t)) (hp : p ≤ w.length) (ht : t ≠ []) :
    t.getLast? = w[p - 1]? := by
  have hs := (split_shape _ _ _ h).1
  have hl : (w.take p).getLast? = t.getLast? := by
    rw [hs, List.getLast?_append]
    cases ht' : t.getLast? with
    | none => simp at ht'; exact absurd ht' ht
    | some y => simp
  rw [← hl, List.getLast?_eq_getElem?]
  simp only [List.length_take, Nat.min_eq_left hp]
  rw [List.getElem?_take]
  have : 0 < p := by
    have := congrArg List.length hs
    simp only [List.length_append, List.length_take, Nat.min_eq_left hp] at this
    have : 0 < t.length := List.length_pos_iff.mpr ht
    omega
  rw [ite_t (by omega)]

/-- The scanner at the LF of a CRLF, from the state `c` right after the CR. -/
theorem closeCtx_of (B : LB) (hB : Shape B) (w : Bytes) (L : Nat) (hL : B.maxSection < 3 * L)
    (s c : MS) (hc : Inv0 B w c) (hcr : c.phase = .cr) (hopen : Open B (w.take c.pos) c)
    (hlf : w[c.pos]? = some bLF)
    (hwin : c.started = true → c.line + 1 < c.pos → c.pos + 1 ≤ c.sect + B.maxSection + 1)
    (hline : s.line = c.line) (hdirty : s.dirty = c.dirty) (hbare : s.bare = c.bare)
    (hfcr : c.bare = true → s.firstCr = c.firstCr)
    (hls : ∀ ls, LsOk B ls c → LsOk B ls s)
    (hwa : s.wordsAt = c.wordsAt) (hsp : s.spaces = c.spaces) (hf1 : s.firstSp = c.firstSp)
    (hf2 : s.secondSp = c.secondSp) (hrows : s.rows = c.rows) (hsect : s.sect = c.sect)
    (hst : s.started = c.started) :
    ∃ ls l, CloseCtx B w L s c.pos ls l := by
  obtain ⟨hle, habs, hpend, hsp2, hi5, hrw, hlast⟩ := hc
  rw [abs_iff] at habs
  obtain ⟨ls, t, hsplit, hp, hl, hph, hlso, hwo⟩ := habs
  have hlt : c.pos < w.length := by
    rcases Nat.lt_or_ge c.pos w.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hlf; cases hlf
  have htl : (w.take c.pos).length = c.pos := by simp; omega
  unfold PhaseOk at hph
  rw [hcr] at hph
  obtain ⟨hlastcr, hfc, hdi, hba⟩ := hph
  obtain ⟨l, rfl⟩ : ∃ l, t = l ++ [bCR] := List.getLast?_eq_some_iff.mp hlastcr
  have hlen := split_length _ _ _ hsplit
  rw [htl] at hlen hl
  simp only [List.length_append, List.length_singleton] at hlen hl
  refine ⟨ls, l, {
    hshape := hB
    hcap := hL
    hlfw := by omega
    hsplit := hsplit
    hlfLF := hlf
    hline := by rw [hline, hl]; omega
    hdirty := by rw [hdirty, hdi]
    hbare := by rw [hbare, hba]; simp
    hfirstCr := fun h => by
      rw [hfcr (by rw [← hbare]; exact h), hfc]
      have hm : bCR ∈ l := by rw [hbare, hba] at h; simpa using h
      rw [beforeCr_append l _ hm]
    hls := hls ls hlso
    hwords := fun h1 h2 => by
      obtain ⟨w1, w2, w3, w4, w5⟩ := hwo h1 h2
      have hsl : startLength c = c.pos - c.line - 1 := by unfold startLength; simp [hcr]
      have hwu : c.wordsAt ≤ c.pos := by omega
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> simp only [hline, hwa, hsp, hf1, hf2]
      · exact w1
      · rw [← range_take_eq w _ _ c.pos hwu]; exact w3
      · rw [← range_take_eq w _ _ c.pos hwu]; exact w4
      · rw [← range_take_eq w _ _ c.pos hwu]; exact w5
      · omega
    hspaces := by rw [hsp]; exact hsp2
    hi5 := fun h1 h2 => by rw [hwa, hline]; exact hi5 (by rw [← hst]; exact h1) h2
    hrows := by rw [hrows, hsect, hline]; exact hrw
    hopen := by
      rcases hopen with h | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨by rw [hst]; exact h1, h2⟩
    hwin := fun h1 h2 => by
      have := hwin (by rw [← hst]; exact h1) (by
        have : l.length ≠ 0 := by simpa using h2
        rw [hl]; omega)
      rw [hsect]; exact this }⟩

end Http1BridgeLinesModel
