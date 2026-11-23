import Http1BridgeLinesRef

/-! # The lines of a section: the reference, one octet at a time

What `Abs` and `Pending` of `Http1BridgeLinesRef` become when the scanner
reads one octet that is not an LF, or changes its phase without reading:
the shortest settled prefix one octet on (`first_snoc_none`), the flaw a
request-line already has once a prefix settled on it (`first_start_flaw`),
and the scanner's view of the unfinished line (`abs_other`, `abs_same`).
Imports no translation. -/

namespace Http1BridgeLinesModel

open Http1Spec Http1BridgeLinesFacts
open Http1Bridge (fieldByte wordByte)

set_option autoImplicit false

/-! ## The shortest settled prefix, one octet more -/

/-- A prefix that settles the section settles every longer octets first. -/
theorem first_append (B : LB) (p u : Bytes) (r : Nat × Out) (h : first B p = some r) :
    first B (p ++ u) = some r := by
  obtain ⟨j, v⟩ := r
  apply first_take B (p ++ u) p.length j v
  simpa using h

theorem first_snoc_none (B : LB) (p : Bytes) (x : Http1Spec.Byte) (h : first B p = none) :
    first B (p ++ [x]) = (verdictAt B (p ++ [x])).map (fun v => (p.length + 1, v)) := by
  rw [first_none_iff] at h
  have h' : NoDec B (p ++ [x]) p.length := by
    rw [← noDec_take B (p ++ [x]) p.length p.length (le_refl _)]
    simpa using h
  have htk : (p ++ [x]).take (p.length + 1) = p ++ [x] :=
    List.take_of_length_le (by simp)
  cases hv : verdictAt B (p ++ [x]) with
  | some v =>
    simp only [Option.map_some]
    have hl : p.length < (p ++ [x]).length := by
      simp only [List.length_append, List.length_singleton]; omega
    exact first_of_noDec B (p ++ [x]) p.length v h' hl (by rw [htk]; exact hv)
  | none =>
    simp only [Option.map_none]
    rw [first_none_iff]
    have := noDec_succ B (p ++ [x]) p.length h' (by rw [htk]; exact hv)
    simpa using this

theorem noDec_of_first (B : LB) (p : Bytes) (h : first B p = none) : NoDec B p p.length :=
  (first_none_iff B p).mp h

/-! ## Unfinished lines -/

theorem open_nil : open_ [] = [] := rfl

theorem open_snoc_other (t : Bytes) (x : Http1Spec.Byte) (hx : x ≠ bCR) :
    open_ (t ++ [x]) = t ++ [x] := by
  simp [open_, hx]

theorem open_snoc_cr (t : Bytes) : open_ (t ++ [bCR]) = t := by
  simp [open_]

theorem open_prefix (t : Bytes) : open_ t <+: t := by
  unfold open_
  split
  · exact List.dropLast_prefix t
  · exact List.prefix_refl t

/-- The unfinished line read further: what it held without a last CR is a
prefix of what it holds now without one. -/
theorem open_mono (t u : Bytes) (h : t <+: u) : open_ t <+: open_ u := by
  by_cases htu : t = u
  · subst htu; exact List.prefix_refl _
  · have hlt : t.length < u.length := by
      have := h.length_le
      rcases Nat.lt_or_eq_of_le this with h1 | h1
      · exact h1
      · exact absurd (List.IsPrefix.eq_of_length h h1) htu
    have h1 : t <+: u.dropLast := by
      obtain ⟨r, rfl⟩ := h
      have hr : r ≠ [] := by
        intro hr; subst hr; simp at hlt
      rw [List.dropLast_append_of_ne_nil hr]
      exact List.prefix_append _ _
    have h2 : u.dropLast <+: open_ u := by
      unfold open_
      split
      · exact List.prefix_refl _
      · exact List.dropLast_prefix u
    exact (open_prefix t).trans (h1.trans h2)

theorem flaw_nil (B : LB) : flaw B [] = none := by
  simp [flaw]

/-- The flaw of a request-line stays as it is read further. -/
theorem flaw_mono (B : LB) (y z : Bytes) (f : Flaw) (h : flaw B y = some f) (hyz : y <+: z) :
    flaw B z = some f := by
  obtain ⟨u, rfl⟩ := hyz
  exact flaw_append B y u f h

/-! ## Prefixes and their lines -/

theorem split_some_of_append (p u : Bytes) (ls : List Bytes) (t : Bytes)
    (h : split (p ++ u) = some (ls, t)) : ∃ ls' t', split p = some (ls', t') := by
  cases hp : split p with
  | none => rw [split_append_none p u hp] at h; cases h
  | some r => exact ⟨r.1, r.2, rfl⟩

/-- A prefix of a request-line that settled the section on a flaw: the
unfinished line has that flaw while the start-line is not read. -/
theorem first_start_flaw (B : LB) :
    ∀ (p : Bytes) (ls : List Bytes) (t : Bytes) (k : Nat) (f : Flaw),
      split p = some (ls, t) → started B ls = false → first B p = some (k, .start f) →
        flaw B (open_ t) = some f := by
  intro p
  induction p using snoc_ind with
  | h0 =>
    intro ls t k f _ _ hf
    rw [first_some_iff] at hf
    simp at hf
    omega
  | h1 p x ih =>
    intro ls t k f hs hst hf
    obtain ⟨ls0, t0, h0⟩ := split_some_of_append p [x] ls t hs
    rw [split_snoc, h0] at hs
    cases hfp : first B p with
    | some r =>
      have hfr := first_append B p [x] r hfp
      rw [hf] at hfr
      cases hfr
      by_cases hx : x = bLF
      · subst hx
        by_cases hc : t0.getLast? = some bCR
        · rw [splitStep_crlf _ _ hc] at hs
          simp only [Option.some.injEq, Prod.mk.injEq] at hs
          obtain ⟨rfl, rfl⟩ := hs
          obtain ⟨_, _, _, hall⟩ := not_started_shape B _ hst
          have hl : t0.dropLast = [] := hall _ (by simp)
          have hst0 : started B ls0 = false := by
            cases h : started B ls0
            · rfl
            · rw [started_snoc B ls0 _ h] at hst; cases hst
          have := ih ls0 t0 k f h0 hst0 hfp
          have ht0 : open_ t0 = [] := by
            unfold open_; rw [hc]; simpa using hl
          rw [ht0, flaw_nil] at this
          cases this
        · rw [splitStep_bare _ _ hc] at hs; cases hs
      · rw [splitStep_other _ _ _ hx] at hs
        simp only [Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        exact flaw_mono B _ _ f (ih ls0 t0 k f h0 hst hfp) (open_mono _ _ (List.prefix_append _ _))
    | none =>
      rw [first_snoc_none B p x hfp] at hf
      by_cases hx : x = bLF
      · subst hx
        by_cases hc : t0.getLast? = some bCR
        · rw [splitStep_crlf _ _ hc] at hs
          simp only [Option.some.injEq, Prod.mk.injEq] at hs
          obtain ⟨rfl, rfl⟩ := hs
          rw [verdictAt_crlf B p ls0 t0 h0 hc] at hf
          unfold closeVerdict at hf
          have hst0 : started B ls0 = false := by
            cases h : started B ls0
            · rfl
            · rw [started_snoc B ls0 _ h] at hst; cases hst
          rw [hst0, hst] at hf
          simp at hf
        · rw [splitStep_bare _ _ hc] at hs; cases hs
      · rw [splitStep_other _ _ _ hx] at hs
        simp only [Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        rw [verdictAt_other B p x ls0 t0 h0 hx] at hf
        unfold openVerdict at hf
        rw [hst] at hf
        cases hw : B.whole
        · cases hwd : B.words
          · simp [hw, hwd] at hf
          · simp only [hw, hwd, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hf
            cases hfl : flaw B (open_ (t0 ++ [x])) with
            | none => rw [hfl] at hf; simp at hf
            | some g =>
              rw [hfl] at hf
              simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, Out.start.injEq] at hf
              rw [hf.2]
        · simp only [hw, Bool.or_true, ↓reduceIte] at hf
          split at hf <;> simp at hf

/-! ## The invariant inside the loop -/

/-- The bounds of the sections the decoder reads (`LB.Profile`), and a head
counted whole counts its closing empty line, as the decoder's response head
does. -/
def Shape (B : LB) : Prop := B.Profile ∧ (B.whole = true → B.countsEnd = true)

/-- What may settle the octets `q` while the loop is still free to read on:
nothing, or a request-line flaw. -/
def Open (B : LB) (q : Bytes) (s : MS) : Prop :=
  NoDec B q q.length ∨ (s.started = false ∧ B.words = true ∧ ∃ k f, first B q = some (k, .start f))

/-- A field line that just ended is within the line limit: the scanner
kept it as a row. -/
def LastOk (B : LB) (q : Bytes) : Prop :=
  ∀ ls l, split q = some (ls ++ [l], []) → started B ls = true → l ≠ [] →
    Http1BridgeLinesFacts.lineOver B ls l = false

theorem lastOk_of (B : LB) (q : Bytes) (ls : List Bytes) (l : Bytes)
    (h : split q = some (ls ++ [l], []))
    (hl : started B ls = true → l ≠ [] → Http1BridgeLinesFacts.lineOver B ls l = false) :
    LastOk B q := by
  intro ls2 l2 h2
  rw [h] at h2
  simp only [Option.some.injEq, Prod.mk.injEq, and_true] at h2
  obtain ⟨h3, h4⟩ := List.append_inj' h2 rfl
  simp only [List.cons.injEq, and_true] at h4
  subst h3; subst h4
  exact hl

theorem lastOk_of_open (B : LB) (q : Bytes) (ls : List Bytes) (t : Bytes)
    (h : split q = some (ls, t)) (ht : t ≠ []) : LastOk B q := by
  intro ls2 l2 h2
  rw [h] at h2
  simp only [Option.some.injEq, Prod.mk.injEq] at h2
  exact absurd h2.2 ht

/-- The scanner, inside its loop on the octets `w`, looked at the first
`s.pos` of them: it keeps what they say (`Abs`), only what `Pending` allows
settles them, and it has room for every field line a section within its
limit can have (three octets each, at least). -/
def Inv0 (B : LB) (w : Bytes) (s : MS) : Prop :=
  s.pos ≤ w.length ∧ Abs B (w.take s.pos) s ∧ Pending B (w.take s.pos) s ∧ s.spaces ≤ 2 ∧
    (s.started = false → B.words = false → s.wordsAt = s.line) ∧
    3 * s.rows.length + s.sect ≤ s.line ∧ LastOk B (w.take s.pos)

/-- `Inv0` between turns of the loop: a state in the bare-CR phase right after
a CR came from the phase after a CR, at an octet that is neither LF nor CR,
which the next turn reads. -/
def Inv (B : LB) (w : Bytes) (s : MS) : Prop :=
  Inv0 B w s ∧
    (s.phase = .bare → (w.take s.pos).getLast? = some bCR →
      (s.started = false → B.words = true → s.wordsAt < s.pos) ∧
        ∃ x, w[s.pos]? = some x ∧ x ≠ bLF ∧ x ≠ bCR)

/-- The fields of the scanner that only the end of a line moves. -/
def LsOk (B : LB) (ls : List Bytes) (s : MS) : Prop :=
  s.empties = skipped B ls ∧ s.started = started B ls ∧ s.sect = sec B ls ∧
    s.proper = proper B ls ∧
    s.start = (if B.startLine && started B ls then
      rowM (off ls (skipped B ls)) (ls.getD (skipped B ls) []) else MRow.empty) ∧
    s.rows = (placed B ls).2.map (fun p => rowM p.1 p.2)

theorem abs_iff (B : LB) (q : Bytes) (s : MS) :
    Abs B q s ↔ ∃ ls t, split q = some (ls, t) ∧ s.pos = q.length ∧
      s.line = q.length - t.length ∧ PhaseOk t s ∧ LsOk B ls s ∧ WordsOk B q ls s := by
  unfold Abs LsOk
  constructor
  · rintro ⟨ls, t, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    exact ⟨ls, t, h1, h2, h3, h4, ⟨h5, h6, h7, h8, h9, h10⟩, h11⟩
  · rintro ⟨ls, t, h1, h2, h3, h4, ⟨h5, h6, h7, h8, h9, h10⟩, h11⟩
    exact ⟨ls, t, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

theorem take_succ_of (w : Bytes) (i : Nat) (x : Http1Spec.Byte) (h : w[i]? = some x) :
    w.take (i + 1) = w.take i ++ [x] := by
  rw [List.take_add_one, h]; rfl

theorem range_snoc (q : Bytes) (x : Http1Spec.Byte) (a e : Nat) (he : e ≤ q.length) :
    range (q ++ [x]) a e = range q a e := by
  unfold range
  rw [List.take_append_of_le_length he]

theorem startLength_le (s : MS) : startLength s ≤ s.pos - s.line := by
  unfold startLength; split <;> omega

/-- One octet, not an LF, read inside the line: the lines stay, the
unfinished line grows by it. -/
theorem abs_other (B : LB) (q : Bytes) (ls : List Bytes) (t : Bytes) (s s' : MS)
    (x : Http1Spec.Byte) (hsplit : split q = some (ls, t)) (hx : x ≠ bLF) (habs : Abs B q s)
    (hpos : s'.pos = s.pos + 1) (hline : s'.line = s.line)
    (hls : LsOk B ls s → LsOk B ls s')
    (hwa : s'.wordsAt = s.wordsAt) (hsp : s'.spaces = s.spaces) (hf1 : s'.firstSp = s.firstSp)
    (hf2 : s'.secondSp = s.secondSp) (hsl : startLength s ≤ startLength s')
    (hph : PhaseOk (t ++ [x]) s') :
    Abs B (q ++ [x]) s' := by
  rw [abs_iff] at habs ⊢
  obtain ⟨ls, t, h0, hp, hl, _, hlo, hwo⟩ := habs
  rw [hsplit] at h0
  simp only [Option.some.injEq, Prod.mk.injEq] at h0
  obtain ⟨rfl, rfl⟩ := h0
  have hlen := split_length q ls t hsplit
  refine ⟨ls, t ++ [x], ?_, ?_, ?_, hph, hls hlo, ?_⟩
  · rw [split_snoc, hsplit, splitStep_other _ _ _ hx]
  · simp [hpos, hp]
  · simp only [List.length_append, List.length_singleton, hline, hl]; omega
  · intro hst hwd
    have hst : started B ls = false := hst
    obtain ⟨h1, h2, h3, h4, h5⟩ := hwo hst hwd
    have hsl0 := startLength_le s
    have hrg : range (q ++ [x]) s.line s.wordsAt = range q s.line s.wordsAt :=
      range_snoc q x _ _ (by omega)
    simp only [hline, hwa, hsp, hf1, hf2, hrg]
    exact ⟨h1, by omega, h3, h4, h5⟩

/-- The scanner changes its phase without reading. -/
theorem abs_same (B : LB) (q : Bytes) (ls : List Bytes) (t : Bytes) (s s' : MS)
    (hsplit : split q = some (ls, t)) (habs : Abs B q s)
    (hpos : s'.pos = s.pos) (hline : s'.line = s.line)
    (hls : LsOk B ls s → LsOk B ls s')
    (hwa : s'.wordsAt = s.wordsAt) (hsp : s'.spaces = s.spaces) (hf1 : s'.firstSp = s.firstSp)
    (hf2 : s'.secondSp = s.secondSp)
    (hsl : started B ls = false → B.words = true → s.wordsAt ≤ s.line + startLength s')
    (hph : PhaseOk t s') :
    Abs B q s' := by
  rw [abs_iff] at habs ⊢
  obtain ⟨ls, t, h0, hp, hl, _, hlo, hwo⟩ := habs
  rw [hsplit] at h0
  simp only [Option.some.injEq, Prod.mk.injEq] at h0
  obtain ⟨rfl, rfl⟩ := h0
  refine ⟨ls, t, hsplit, by rw [hpos, hp], by rw [hline, hl], hph, hls hlo, ?_⟩
  intro hst hwd
  obtain ⟨h1, h2, h3, h4, h5⟩ := hwo hst hwd
  simp only [hline, hwa, hsp, hf1, hf2]
  exact ⟨h1, hsl hst hwd, h3, h4, h5⟩

/-- One octet, not an LF, after octets that may settle nothing but a
request-line flaw. -/
theorem pending_other (B : LB) (q : Bytes) (ls : List Bytes) (t : Bytes) (s s' : MS)
    (x : Http1Spec.Byte) (hsplit : split q = some (ls, t)) (hx : x ≠ bLF)
    (hst : s.started = started B ls) (hsect : s.sect = sec B ls)
    (hst' : s'.started = s.started) (hsect' : s'.sect = s.sect)
    (hopen : Open B q s) :
    Pending B (q ++ [x]) s' := by
  rcases hopen with hn | ⟨h1, h2, k, f, hf⟩
  · have hf0 : first B q = none := (first_none_iff B q).mpr hn
    have hv := verdictAt_other B q x ls t hsplit hx
    have hfs := first_snoc_none B q x hf0
    rw [hv] at hfs
    unfold openVerdict at hfs
    have hlen := split_length q ls t hsplit
    by_cases hc : (started B ls || B.whole) = true
    · rw [ite_t hc] at hfs
      by_cases hz : size B ls (t ++ [x]) > B.maxSection
      · rw [ite_t hz] at hfs
        right; right
        refine ⟨?_, ?_, ?_⟩
        · rw [hst', hst]; simpa using hc
        · unfold size at hz
          simp only [List.length_append, List.length_singleton] at hz ⊢
          rw [hsect', hsect]
          split at hz <;> omega
        · rw [hfs]; simp
      · rw [ite_f hz] at hfs
        left
        exact noDec_of_first B _ hfs
    · rw [ite_f hc] at hfs
      by_cases hwd : B.words = true
      · rw [ite_t hwd] at hfs
        cases hfl : flaw B (open_ (t ++ [x])) with
        | none =>
          rw [hfl] at hfs
          left; exact noDec_of_first B _ hfs
        | some g =>
          rw [hfl] at hfs
          right; left
          refine ⟨?_, hwd, _, g, hfs⟩
          rw [hst', hst]; simp at hc; exact hc.1
      · rw [ite_f hwd] at hfs
        left; exact noDec_of_first B _ hfs
  · right; left
    exact ⟨by rw [hst']; exact h1, h2, k, f, first_append B q [x] _ hf⟩

end Http1BridgeLinesModel
