import Http1ChunkLineFacts
import Http1Reference.ChunkedFacts7

/-! # A chunk-size line's verdict, and the reference's chunk reader

`Http1ChunkLineFacts` says what a chunk-size line reader reads from any
octets, in the spec's words: the first line (`LineOk`), the first octet after
which no line can follow (`Viable` no longer holds), or octets that can still
begin a line. The reference's chunk reader (`fr` of `Http1Reference`, the
chunks of `chunkedRun`) reads the same line through `readSizeLine`,
`parseChunkLine` and `chunkLinePrefixB`. For a recipient that rejects a bare
CR (`strictChoices`, RFC 9112 2.2) the two agree:

* `more_of_viable`: octets with no LF that can still begin a line leave the
  chunks unfinished;
* `broken_of_not_viable`: octets that hold no line and cannot begin one make
  the chunks `badChunked`, whatever follows;
* `lineOk_strict`: a line is a clean chunk-size line and its CRLF. -/

namespace Http1ChunkFrame

open Http1Spec Http1Spec.Ref Http1Spec.Ref.ChunkedFacts

set_option autoImplicit false

/-- The octets a strict recipient can still read as the start of a line. -/
abbrev Viable (p : Bytes) : Prop := Http1ChunkLineFacts.Viable strictChoices p

/-- A strict recipient's line. -/
abbrev LineOk (s : Bytes) (size : Nat) : Prop := Http1ChunkLineFacts.LineOk strictChoices s size

theorem lineOk_strict {S : Bytes} {v : Nat} (h : LineOk S v) :
    ∃ l e, S = l ++ [bCR, bLF] ∧ Clean l ∧ parseChunkLine l = some (v, e) := by
  obtain ⟨raw, line, exts, rfl, hlf, hn, hc⟩ := h
  obtain ⟨hl, hcr⟩ := (Http1ChunkLineFacts.normCR_iff strictChoices raw line).mp hn
  have hcr := hcr rfl
  rw [Http1ChunkLineFacts.norm_of_no_cr raw hcr] at hl
  subst hl
  exact ⟨line, exts, rfl, clean_iff.mpr ⟨hcr, hlf⟩, (parseChunkLine_iff _ _ _).mpr hc⟩

theorem lineOk_of {l : Bytes} {v : Nat} {e : List ChunkExt} (hl : Clean l)
    (hp : parseChunkLine l = some (v, e)) : LineOk (l ++ [bCR, bLF]) v :=
  ⟨l, l, e, rfl, (clean_iff.mp hl).2,
    (Http1ChunkLineFacts.normCR_iff strictChoices l l).mpr
      ⟨(Http1ChunkLineFacts.norm_of_no_cr l (clean_iff.mp hl).1).symm, fun _ => (clean_iff.mp hl).1⟩,
    (parseChunkLine_iff _ _ _).mp hp⟩

/-- A clean list holds no CR. -/
theorem no_cr {l : Bytes} (hl : Clean l) : bCR ∉ l := (clean_iff.mp hl).1

theorem viable_clean {l : Bytes} (hl : Clean l) : Viable l ↔ chunkLinePrefixB l = true := by
  constructor
  · rintro ⟨ext, size, h⟩
    obtain ⟨m, e, hS, _, hp⟩ := lineOk_strict h
    rcases List.append_eq_append_iff.mp hS with ⟨a', rfl, _⟩ | ⟨c', rfl, hc⟩
    · exact (chunkLinePrefixB_iff l).mpr ⟨a', size, e, (parseChunkLine_iff _ _ _).mp hp⟩
    · cases c' with
      | nil => simpa using prefixB_of_parse hp
      | cons z c' =>
        simp only [List.cons_append, List.cons.injEq] at hc
        obtain ⟨rfl, _⟩ := hc
        exact absurd (by simp) (no_cr hl)
  · intro h
    obtain ⟨x, n, es, hc⟩ := (chunkLinePrefixB_iff l).mp h
    exact ⟨x ++ [bCR, bLF], n, by
      simpa using lineOk_of (clean_of_sizeLine hc) ((parseChunkLine_iff _ _ _).mpr hc)⟩

theorem viable_cr {l : Bytes} (hl : Clean l) :
    Viable (l ++ [bCR]) ↔ (parseChunkLine l).isSome = true := by
  constructor
  · rintro ⟨ext, size, h⟩
    obtain ⟨m, e, hS, hm, hp⟩ := lineOk_strict h
    rw [List.append_assoc, List.singleton_append] at hS
    rcases List.append_eq_append_iff.mp hS with ⟨a', rfl, hc⟩ | ⟨c', rfl, hc⟩
    · cases a' with
      | nil => simp only [List.append_nil] at hp; simp [hp]
      | cons z a' =>
        simp only [List.cons_append, List.cons.injEq] at hc
        obtain ⟨rfl, _⟩ := hc
        exact absurd (by simp) (no_cr hm)
    · cases c' with
      | nil => simp [hp]
      | cons z c' =>
        simp only [List.cons_append, List.cons.injEq] at hc
        obtain ⟨rfl, _⟩ := hc
        exact absurd (by simp) (no_cr hl)
  · intro h
    obtain ⟨⟨v, e⟩, hp⟩ := Option.isSome_iff_exists.mp h
    exact ⟨[bLF], v, by simpa using lineOk_of hl hp⟩

theorem not_viable_bad_cr {l : Bytes} (hl : Clean l) {y : Http1Spec.Byte} (hy : y ≠ bLF) (r : Bytes) :
    ¬ Viable (l ++ bCR :: y :: r) := by
  rintro ⟨ext, size, h⟩
  obtain ⟨m, e, hS, hm, _⟩ := lineOk_strict h
  rw [List.append_assoc] at hS
  rcases List.append_eq_append_iff.mp hS with ⟨a', rfl, hc⟩ | ⟨c', rfl, hc⟩
  · cases a' with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at hc
      exact hy hc.2.1
    | cons z a' =>
      simp only [List.cons_append, List.cons.injEq] at hc
      obtain ⟨rfl, _⟩ := hc
      exact absurd (by simp) (no_cr hm)
  · cases c' with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at hc
      exact hy hc.2.1.symm
    | cons z c' =>
      simp only [List.cons_append, List.cons.injEq] at hc
      obtain ⟨rfl, _⟩ := hc
      exact absurd (by simp) (no_cr hl)

variable (lim : Option BodyLimits) (c : Bytes)

/-- Octets with no LF that can still begin a line: the chunks are not over. -/
theorem more_of_viable {S : Bytes} (hv : Viable S) (hlf : bLF ∉ S) : fr lim c S = .more c := by
  obtain ⟨l, hl, hs⟩ := size_cases S
  rcases hs with rfl | rfl | ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨y, r, hy, rfl⟩
  · rw [fr_unf lim c hl, (viable_clean hl).mp hv]
    rfl
  · rw [fr_unfcr lim c hl, (viable_cr hl).mp hv]
    rfl
  · exact absurd (by simp) hlf
  · exact absurd (by simp) hlf
  · exact absurd hv (not_viable_bad_cr hl hy r)

/-- Octets that hold no line and cannot begin one: the chunks are broken. -/
theorem broken_of_not_viable {S : Bytes} (hno : ∀ j < S.length, ∀ w, ¬ LineOk (S.take j) w)
    (hnv : ¬ Viable S) : fr lim c S = .broken c .badChunked := by
  obtain ⟨l, hl, hs⟩ := size_cases S
  rcases hs with rfl | rfl | ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨y, r, hy, rfl⟩
  · rw [fr_unf lim c hl]
    cases hb : chunkLinePrefixB S with
    | true => exact absurd ((viable_clean hl).mpr hb) hnv
    | false => rfl
  · rw [fr_unfcr lim c hl]
    cases hb : (parseChunkLine l).isSome with
    | true => exact absurd ((viable_cr hl).mpr hb) hnv
    | false => rfl
  · cases hp : parseChunkLine l with
    | none => exact fr_none lim c hl hp r
    | some p =>
      obtain ⟨v, e⟩ := p
      have hline := lineOk_of hl hp
      cases r with
      | nil => exact absurd ⟨[], v, by simpa using hline⟩ hnv
      | cons z r =>
        have ht : (l ++ bCR :: bLF :: z :: r).take (l.length + 2) = l ++ [bCR, bLF] := by
          rw [show l ++ bCR :: bLF :: z :: r = (l ++ [bCR, bLF]) ++ z :: r by simp,
            List.take_left' (by simp)]
        exact absurd (by rw [ht]; exact hline) (hno (l.length + 2) (by simp) v)
  · exact fr_bad_lf lim c hl r
  · exact fr_bad_cr lim c hl hy r

/-- A broken run of chunks stays broken whatever follows. -/
theorem broken_append {S c' : Bytes} {e : RequestError} (h : fr lim c S = .broken c' e)
    (y : Bytes) : fr lim c (S ++ y) = .broken c' e := by
  have := fr_append lim y S.length S c (le_refl _)
  rw [h] at this
  exact this

end Http1ChunkFrame
