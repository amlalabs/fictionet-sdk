import Http1Reference.ChunkedFacts4

/-!
# More octets, and the trailer section on each shape (RFC 9112 7.1, 7.1.2)

What the chunk reader answers when more octets follow, what `trailerRun`
answers on each of the three shapes of the trailer octets, and the spec's
relations about a chunked body in terms of its chunks (`Framed`) and those
shapes.
-/

namespace Http1Spec.Ref.ChunkedFacts

set_option autoImplicit false

/-! ## More octets after the ones read -/

theorem prefix_take : ∀ (r x : Bytes) (size : Nat), r.length ≤ size → r <+: (r ++ x).take size
  | [], _, _, _ => List.nil_prefix
  | a :: r, x, 0, h => by simp at h
  | a :: r, x, size + 1, h => by
    simp only [List.cons_append, List.take_succ_cons]
    exact List.cons_prefix_cons.mpr ⟨rfl, prefix_take r x size (by simpa using h)⟩

/-- The content before the chunks read is kept. -/
theorem fr_content (lim : Option BodyLimits) : ∀ (n : Nat) (s c : Bytes), s.length ≤ n →
    c <+: (fr lim c s).content
  | n, s, c, hn => by
    obtain ⟨l, hl, hs⟩ := size_cases s
    rcases hs with hs | hs | ⟨r, hs⟩ | ⟨r, hs⟩ | ⟨y, r, hy, hs⟩
    · subst hs
      rw [fr_unf lim c hl]
      split <;> exact List.prefix_refl _
    · subst hs
      rw [fr_unfcr lim c hl]
      split <;> exact List.prefix_refl _
    · subst hs
      cases hp : parseChunkLine l with
      | none =>
        rw [fr_none lim c hl hp]
        exact List.prefix_refl _
      | some p =>
        obtain ⟨size, e⟩ := p
        by_cases hz : size = 0
        · subst hz
          rw [fr_last lim c hl hp]
          exact List.prefix_refl _
        · by_cases ho : over lim c.length size = true
          · rw [fr_over lim c hl hp hz ho]
            exact List.prefix_refl _
          · have ho : over lim c.length size = false := by simpa using ho
            rcases data_cases r size with hr | ⟨d, x, hr, hd⟩ | ⟨d, x, y', r', hr, hd⟩
            · rw [fr_short lim c hl hp hz ho hr]
              exact List.prefix_append _ _
            · subst hr
              rw [fr_cr lim c hl hp hz ho hd]
              split <;> exact List.prefix_append _ _
            · subst hr
              by_cases hxy : (x == bCR && y' == bLF) = true
              · obtain ⟨rfl, rfl⟩ : x = bCR ∧ y' = bLF := by simpa using hxy
                rw [fr_chunk lim c hl hp hz ho hd]
                cases n with
                | zero => simp at hn
                | succ n =>
                  exact (List.prefix_append c d).trans (fr_content lim n r' (c ++ d) (by
                    simp only [List.length_append, List.length_cons] at hn
                    omega))
              · have hxy : (x == bCR && y' == bLF) = false := by simpa using hxy
                rw [fr_bad_end lim c hl hp hz ho hd hxy]
                exact List.prefix_append _ _
    · subst hs
      rw [fr_bad_lf lim c hl]
      exact List.prefix_refl _
    · subst hs
      rw [fr_bad_cr lim c hl hy]
      exact List.prefix_refl _

/-- The octets of a chunk's data that are in are in the content. -/
theorem fr_data (lim : Option BodyLimits) {l : Bytes} {size : Nat} {e : List ChunkExt}
    (hl : Clean l) (hp : parseChunkLine l = some (size, e)) (hz : size ≠ 0) (c : Bytes)
    (ho : over lim c.length size = false) (r : Bytes) :
    c ++ r.take size <+: (fr lim c (l ++ bCR :: bLF :: r)).content := by
  rcases data_cases r size with hr | ⟨d, x, hr, hd⟩ | ⟨d, x, y', r', hr, hd⟩
  · rw [fr_short lim c hl hp hz ho hr, List.take_of_length_le hr]
    exact List.prefix_refl _
  · subst hr
    rw [fr_cr lim c hl hp hz ho hd, List.take_left' hd]
    split <;> exact List.prefix_refl _
  · subst hr
    rw [List.take_left' hd]
    by_cases hxy : (x == bCR && y' == bLF) = true
    · obtain ⟨rfl, rfl⟩ : x = bCR ∧ y' = bLF := by simpa using hxy
      rw [fr_chunk lim c hl hp hz ho hd]
      exact fr_content lim _ r' (c ++ d) (Nat.le_refl _)
    · have hxy : (x == bCR && y' == bLF) = false := by simpa using hxy
      rw [fr_bad_end lim c hl hp hz ho hd hxy]
      exact List.prefix_refl _

/-- How the answer for some octets and the answer for those octets and `x`
after them go together. -/
def Grows (x : Bytes) : Frame → Frame → Prop
  | .trailer c t, G => G = .trailer c (t ++ x)
  | .more c, G => c <+: G.content
  | .broken c e, G => G = .broken c e

theorem fr_append (lim : Option BodyLimits) (x : Bytes) : ∀ (n : Nat) (s c : Bytes),
    s.length ≤ n → Grows x (fr lim c s) (fr lim c (s ++ x))
  | n, s, c, hn => by
    obtain ⟨l, hl, hs⟩ := size_cases s
    rcases hs with hs | hs | ⟨r, hs⟩ | ⟨r, hs⟩ | ⟨y, r, hy, hs⟩
    · subst hs
      rw [fr_unf lim c hl]
      split
      · exact fr_content lim _ _ c (Nat.le_refl _)
      · rename_i hb
        have hb : chunkLinePrefixB s = false := by simpa using hb
        show fr lim c (s ++ x) = _
        obtain ⟨m, hm, hx⟩ := size_cases x
        have hlm := clean_append hl hm
        rcases hx with hx | hx | ⟨r, hx⟩ | ⟨r, hx⟩ | ⟨y, r, hy, hx⟩
        · rw [hx, fr_unf lim c hlm, (prefixB_false_append hb m).1]
          rfl
        · rw [hx, ← List.append_assoc, fr_unfcr lim c hlm, (prefixB_false_append hb m).2]
          rfl
        · rw [hx, ← List.append_assoc, fr_none lim c hlm (prefixB_false_append hb m).2]
        · rw [hx, ← List.append_assoc, fr_bad_lf lim c hlm]
        · rw [hx, ← List.append_assoc, fr_bad_cr lim c hlm hy]
    · subst hs
      rw [fr_unfcr lim c hl]
      split
      · exact fr_content lim _ _ c (Nat.le_refl _)
      · rename_i hb
        show fr lim c (l ++ [bCR] ++ x) = _
        cases x with
        | nil => rw [List.append_nil, fr_unfcr lim c hl, ite_eq_right hb]
        | cons y r =>
          have e : l ++ [bCR] ++ y :: r = l ++ bCR :: y :: r := by simp
          rw [e]
          by_cases hy : y = bLF
          · subst hy
            have hp : parseChunkLine l = none := by
              cases hp : parseChunkLine l with
              | none => rfl
              | some p => simp [hp] at hb
            rw [fr_none lim c hl hp]
          · rw [fr_bad_cr lim c hl hy]
    · subst hs
      have e : l ++ bCR :: bLF :: r ++ x = l ++ bCR :: bLF :: (r ++ x) := by simp
      rw [e]
      cases hp : parseChunkLine l with
      | none =>
        rw [fr_none lim c hl hp, fr_none lim c hl hp]
        exact rfl
      | some p =>
        obtain ⟨size, es⟩ := p
        by_cases hz : size = 0
        · subst hz
          rw [fr_last lim c hl hp, fr_last lim c hl hp]
          exact rfl
        · by_cases ho : over lim c.length size = true
          · rw [fr_over lim c hl hp hz ho, fr_over lim c hl hp hz ho]
            exact rfl
          · have ho : over lim c.length size = false := by simpa using ho
            rcases data_cases r size with hr | ⟨d, x0, hr, hd⟩ | ⟨d, x0, y0, r', hr, hd⟩
            · rw [fr_short lim c hl hp hz ho hr]
              show c ++ r <+: _
              exact ((List.prefix_append_right_inj c).mpr (prefix_take r x size hr)).trans
                (fr_data lim hl hp hz c ho (r ++ x))
            · subst hr
              rw [fr_cr lim c hl hp hz ho hd]
              split
              · show c ++ d <+: _
                have := fr_data lim hl hp hz c ho (d ++ [x0] ++ x)
                rw [List.append_assoc, List.take_left' hd] at this
                rw [List.append_assoc]
                exact this
              · rename_i hx0
                show fr lim c (l ++ bCR :: bLF :: (d ++ [x0] ++ x)) = _
                cases x with
                | nil => rw [List.append_nil, fr_cr lim c hl hp hz ho hd, ite_eq_right hx0]
                | cons y r2 =>
                  have e2 : d ++ [x0] ++ y :: r2 = d ++ x0 :: y :: r2 := by simp
                  have hx0' : (x0 == bCR && y == bLF) = false := by
                    cases hc : x0 == bCR with
                    | false => rfl
                    | true => exact absurd hc hx0
                  rw [e2, fr_bad_end lim c hl hp hz ho hd hx0']
            · subst hr
              have e2 : d ++ x0 :: y0 :: r' ++ x = d ++ x0 :: y0 :: (r' ++ x) := by simp
              rw [e2]
              by_cases hxy : (x0 == bCR && y0 == bLF) = true
              · obtain ⟨rfl, rfl⟩ : x0 = bCR ∧ y0 = bLF := by simpa using hxy
                rw [fr_chunk lim c hl hp hz ho hd, fr_chunk lim c hl hp hz ho hd]
                cases n with
                | zero => simp at hn
                | succ n =>
                  exact fr_append lim x n r' (c ++ d) (by
                    simp only [List.length_append, List.length_cons] at hn
                    omega)
              · have hxy : (x0 == bCR && y0 == bLF) = false := by simpa using hxy
                rw [fr_bad_end lim c hl hp hz ho hd hxy, fr_bad_end lim c hl hp hz ho hd hxy]
                exact rfl
    · subst hs
      have e : l ++ bLF :: r ++ x = l ++ bLF :: (r ++ x) := by simp
      rw [e, fr_bad_lf lim c hl, fr_bad_lf lim c hl]
      exact rfl
    · subst hs
      have e : l ++ bCR :: y :: r ++ x = l ++ bCR :: y :: (r ++ x) := by simp
      rw [e, fr_bad_cr lim c hl hy, fr_bad_cr lim c hl hy]
      exact rfl

/-! ## The trailer section on each shape -/

/-- The server's size limits on the trailer octets counted. -/
def tooLarge (b : BodyLimits) (part : Bytes) : Bool :=
  decide (part.length > b.maxTrailer) || fieldLineTooLongB b.maxFieldLine part

/-- The octets counted while the section is unfinished. -/
def unfPart (sect tail : Bytes) : Bytes := if tail == [bCR] then sect else sect ++ tail

theorem take_sect (sect rest : Bytes) :
    (sect ++ bCR :: bLF :: rest).take ((sect ++ bCR :: bLF :: rest).length - 2 - rest.length) =
      sect := by
  apply List.take_left'
  simp only [List.length_append, List.length_cons]
  omega

theorem part_unf (sect tail : Bytes) (ls : List Bytes) :
    trailerPart (sect ++ tail) (.inFields [] ls tail) = unfPart sect tail := by
  show (if tail == [bCR] then (sect ++ tail).dropLast else sect ++ tail) = _
  unfold unfPart
  by_cases ht : tail = [bCR]
  · subst ht
    simp
  · simp [ht]

theorem lf_notin_cr : bLF ∉ [bCR] := by decide

section
variable {ch : Choices} (h : StrictLines ch)
include h

theorem tr_complete_client {sect : Bytes} {ls : List Bytes} (hl : Lines ch sect ls)
    (b : BodyLimits) (c rest : Bytes) :
    trailerRun false b c (sect ++ bCR :: bLF :: rest) =
      match parseFieldsFold ls with
      | some ts => if tooLarge b sect then .broken c .trailerTooLarge else .done c ts rest
      | none => .broken c .badChunked := by
  unfold trailerRun
  rw [scan_complete h hl rest]
  simp only [trailerPart, take_sect]
  rfl

theorem tr_complete_server {sect : Bytes} {ls : List Bytes} (hl : Lines ch sect ls)
    (b : BodyLimits) (c rest : Bytes) :
    trailerRun true b c (sect ++ bCR :: bLF :: rest) =
      if hasFoldB ls then .broken c .obsFold
      else if tooLarge b sect then .broken c .trailerTooLarge
      else
        match parseFieldsStrict ls with
        | some ts => .done c ts rest
        | none => .broken c .badChunked := by
  unfold trailerRun
  rw [scan_complete h hl rest]
  simp only [trailerPart, take_sect]
  rfl

theorem tr_unf_client {sect tail : Bytes} {ls : List Bytes} (hl : Lines ch sect ls)
    (ht : bLF ∉ tail) (b : BodyLimits) (c : Bytes) :
    trailerRun false b c (sect ++ tail) =
      if (trailerLinesOk false ls && trailerTailOk (!ls.isEmpty) tail) = true then
        if tooLarge b (unfPart sect tail) then .broken c .trailerTooLarge else .more c
      else .broken c .badChunked := by
  unfold trailerRun
  rw [scan_unfinished h hl ht]
  simp only [part_unf]
  cases (trailerLinesOk false ls && trailerTailOk (!ls.isEmpty) tail) <;> rfl

theorem tr_unf_server {sect tail : Bytes} {ls : List Bytes} (hl : Lines ch sect ls)
    (ht : bLF ∉ tail) (b : BodyLimits) (c : Bytes) :
    trailerRun true b c (sect ++ tail) =
      if tooLarge b (unfPart sect tail) then .broken c .trailerTooLarge
      else if (trailerLinesOk false ls && trailerTailOk (!ls.isEmpty) tail) = true then .more c
      else .broken c .badChunked := by
  unfold trailerRun
  rw [scan_unfinished h hl ht]
  simp only [part_unf]
  rfl

theorem tr_bare_client {sect q : Bytes} {ls : List Bytes} (hl : Lines ch sect ls) (hq : bLF ∉ q)
    (hcr : q.getLast? ≠ some bCR) (r : Bytes) (b : BodyLimits) (c : Bytes) :
    trailerRun false b c (sect ++ (q ++ bLF :: r)) = .broken c .badChunked := by
  unfold trailerRun
  rw [scan_bare h hl hq hcr r]
  rfl

theorem tr_bare_server {sect q : Bytes} {ls : List Bytes} (hl : Lines ch sect ls) (hq : bLF ∉ q)
    (hcr : q.getLast? ≠ some bCR) (r : Bytes) (b : BodyLimits) (c : Bytes) :
    trailerRun true b c (sect ++ (q ++ bLF :: r)) =
      if tooLarge b (sect ++ (q ++ bLF :: r)) then .broken c .trailerTooLarge
      else .broken c .badChunked := by
  unfold trailerRun
  rw [scan_bare h hl hq hcr r]
  rfl

end

/-! ## The spec's relations in terms of the chunks -/

theorem lines_mem_noLF {ch : Choices} {sect : Bytes} {ls : List Bytes} (hl : Lines ch sect ls) :
    ∀ l ∈ ls, bLF ∉ l := by
  induction hl with
  | nil => intro l hl; cases hl
  | cons _ h2 _ _ ih =>
    intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact h2
    · exact ih l hl

theorem nil_section (ch : Choices) (f : Bool) : RecvFieldSection ch false f [] [] :=
  ⟨[], [], [], Each2.nil, by simp, Unfold.nil, Each2.nil⟩

theorem framed_append {ch : Choices} {s d t : Bytes} (hf : Framed ch s d t) (x : Bytes) :
    Framed ch (s ++ x) d (t ++ x) := by
  obtain ⟨parts, chunks, lastRaw, lastLine, exts, he, hp, hlf, hn, hl, hd⟩ := hf
  exact ⟨parts, chunks, lastRaw, lastLine, exts, by rw [he]; simp, hp, hlf, hn, hl, hd⟩

theorem framed_parts {ch : Choices} {parts : List Bytes} {chunks : List Chunk}
    (hp : Each2 (RecvChunk ch) parts chunks) {r d t : Bytes} (hf : Framed ch r d t) :
    Framed ch (concat parts ++ r) (concat (chunks.map (·.data)) ++ d) t := by
  induction hp with
  | nil => simpa [concat] using hf
  | cons hc _ ih =>
    have := framed_cons hc ih
    simpa [concat, List.append_assoc] using this

theorem ccp_parts {ch : Choices} {parts : List Bytes} {chunks : List Chunk}
    (hp : Each2 (RecvChunk ch) parts chunks) {r d : Bytes}
    (hc : Interface.ChunkContentPrefix ch r d) :
    Interface.ChunkContentPrefix ch (concat parts ++ r) (concat (chunks.map (·.data)) ++ d) := by
  induction hp with
  | nil => simpa [concat] using hc
  | cons hck _ ih =>
    have := Interface.ChunkContentPrefix.chunk hck ih
    simpa [concat, List.append_assoc] using this

/-- The octets of the trailer section counted against the limit, as the spec
gives them from the octets after the last-chunk line. -/
def PartOf (ch : Choices) (trailer part : Bytes) : Prop :=
  (∃ sect ls endT rest, trailer = sect ++ endT ++ rest ∧ Lines ch sect ls ∧
      LineEnd ch [] endT ∧ part = sect) ∨
  ((¬ ∃ sect ls endT rest, trailer = sect ++ endT ++ rest ∧ Lines ch sect ls ∧
      LineEnd ch [] endT) ∧
    ((∃ sect ls, trailer = sect ++ [bCR] ∧ Lines ch sect ls ∧ part = sect) ∨
      ((¬ ∃ sect ls, trailer = sect ++ [bCR] ∧ Lines ch sect ls) ∧ part = trailer)))

theorem ctp_framed {ch : Choices} {s part : Bytes} :
    ChunkedTrailerPart ch s part ↔ ∃ d t, Framed ch s d t ∧ PartOf ch t part := by
  constructor
  · rintro ⟨parts, chunks, lastRaw, lastLine, exts, trailer, he, hp, hlf, hn, hl, hpart⟩
    exact ⟨_, trailer, ⟨parts, chunks, lastRaw, lastLine, exts, he, hp, hlf, hn, hl, rfl⟩, hpart⟩
  · rintro ⟨d, t, ⟨parts, chunks, lastRaw, lastLine, exts, he, hp, hlf, hn, hl, _⟩, hpart⟩
    exact ⟨parts, chunks, lastRaw, lastLine, exts, t, he, hp, hlf, hn, hl, hpart⟩

section
variable {ch : Choices} (h : StrictLines ch)
include h

theorem framed_unique {s d t d' t' : Bytes} (hf : Framed ch s d t) (hf' : Framed ch s d' t') :
    d = d' ∧ t = t' := by
  have a := framed_fr h hf []
  have b := framed_fr h hf' []
  rw [a] at b
  injection b with h1 h2
  exact ⟨by simpa using h1, h2⟩

theorem recv_framed {f : Bool} {s rest : Bytes} {cb : ChunkedBody} {tlen : Nat}
    (hr : RecvChunked ch f s cb rest tlen) :
    ∃ sect tl, Framed ch s cb.content (sect ++ bCR :: bLF :: rest) ∧ Lines ch sect tl ∧
      RecvFieldSection ch false f tl cb.trailers ∧ sect.length = tlen := by
  obtain ⟨parts, lastRaw, lastLine, tsect, tlines, endT, he, hp, hlf, hn, hl, hlines, hend, hfs,
    hlen⟩ := hr
  have := lineEnd_strict h hend
  subst this
  exact ⟨tsect, tlines, ⟨parts, cb.chunks, lastRaw, lastLine, cb.lastExts, by rw [he]; simp [CRLF],
    hp, hlf, hn, hl, rfl⟩, hlines, hfs, hlen⟩

omit h in
theorem framed_recv {f : Bool} {s d sect rest : Bytes} {tl : List Bytes} {ts : List Field}
    (hf : Framed ch s d (sect ++ bCR :: bLF :: rest)) (hl : Lines ch sect tl)
    (hfs : RecvFieldSection ch false f tl ts) :
    ∃ cb, RecvChunked ch f s cb rest sect.length ∧ cb.content = d ∧ cb.trailers = ts := by
  obtain ⟨parts, chunks, lastRaw, lastLine, exts, he, hp, hlf, hn, hll, hd⟩ := hf
  exact ⟨⟨chunks, exts, ts⟩, ⟨parts, lastRaw, lastLine, sect, tl, CRLF, by rw [he]; simp [CRLF],
    hp, hlf, hn, hll, hl, Or.inl rfl, hfs, rfl⟩, hd.symm, rfl⟩

theorem ctl_framed {s : Bytes} {tl : List Bytes} :
    ChunkedTrailerLines ch s tl ↔
      ∃ d sect rest, Framed ch s d (sect ++ bCR :: bLF :: rest) ∧ Lines ch sect tl := by
  constructor
  · rintro ⟨parts, chunks, lastRaw, lastLine, exts, tsect, endT, rest, he, hp, hlf, hn, hl,
      hlines, hend⟩
    have := lineEnd_strict h hend
    subst this
    exact ⟨_, tsect, rest, ⟨parts, chunks, lastRaw, lastLine, exts, by rw [he]; simp [CRLF],
      hp, hlf, hn, hl, rfl⟩, hlines⟩
  · rintro ⟨d, sect, rest, ⟨parts, chunks, lastRaw, lastLine, exts, he, hp, hlf, hn, hl, _⟩,
      hlines⟩
    exact ⟨parts, chunks, lastRaw, lastLine, exts, sect, CRLF, rest, by rw [he]; simp [CRLF],
      hp, hlf, hn, hl, hlines, Or.inl rfl⟩

theorem partOf_complete {sect : Bytes} {ls : List Bytes} (hl : Lines ch sect ls)
    (rest part : Bytes) : PartOf ch (sect ++ bCR :: bLF :: rest) part ↔ part = sect := by
  constructor
  · rintro (⟨sect', ls', endT, rest', he, hl', hend, rfl⟩ | ⟨hno, _⟩)
    · rw [lineEnd_strict h hend] at he
      exact (complete_unique h hl hl' (by simpa [CRLF] using he)).1.symm
    · exact absurd ⟨sect, ls, CRLF, rest, by simp [CRLF], hl, Or.inl rfl⟩ hno
  · rintro rfl
    exact Or.inl ⟨part, ls, CRLF, rest, by simp [CRLF], hl, Or.inl rfl, rfl⟩

theorem partOf_unf {sect tail : Bytes} {ls : List Bytes} (hl : Lines ch sect ls)
    (ht : bLF ∉ tail) (part : Bytes) :
    PartOf ch (sect ++ tail) part ↔ part = unfPart sect tail := by
  have hno : ¬ ∃ sect' ls' endT rest, sect ++ tail = sect' ++ endT ++ rest ∧ Lines ch sect' ls' ∧
      LineEnd ch [] endT := by
    rintro ⟨sect', ls', endT, rest', he, hl', hend⟩
    rw [lineEnd_strict h hend] at he
    exact complete_not_unfinished h hl' hl ht (by simpa [CRLF] using he.symm)
  by_cases htc : tail = [bCR]
  · subst htc
    have hu : unfPart sect [bCR] = sect := by simp [unfPart]
    rw [hu]
    constructor
    · rintro (⟨sect', ls', endT, rest', he, hl', hend, rfl⟩ | ⟨_, ⟨sect', ls', he, hl', rfl⟩ |
        ⟨hn2, _⟩⟩)
      · exact absurd ⟨_, ls', endT, rest', he, hl', hend⟩ hno
      · exact (unfinished_unique h hl hl' lf_notin_cr lf_notin_cr he).1.symm
      · exact absurd ⟨sect, ls, rfl, hl⟩ hn2
    · rintro rfl
      exact Or.inr ⟨hno, Or.inl ⟨part, ls, rfl, hl, rfl⟩⟩
  · have hu : unfPart sect tail = sect ++ tail := by simp [unfPart, htc]
    rw [hu]
    constructor
    · rintro (⟨sect', ls', endT, rest', he, hl', hend, rfl⟩ | ⟨_, ⟨sect', ls', he, hl', rfl⟩ |
        ⟨_, rfl⟩⟩)
      · exact absurd ⟨_, ls', endT, rest', he, hl', hend⟩ hno
      · exact absurd (unfinished_unique h hl hl' ht lf_notin_cr he).2.2 htc
      · rfl
    · rintro rfl
      refine Or.inr ⟨hno, Or.inr ⟨?_, rfl⟩⟩
      rintro ⟨sect', ls', he, hl'⟩
      exact htc (unfinished_unique h hl hl' ht lf_notin_cr he).2.2

theorem partOf_bare {sect q : Bytes} {ls : List Bytes} (hl : Lines ch sect ls) (hq : bLF ∉ q)
    (hcr : q.getLast? ≠ some bCR) (r part : Bytes) :
    PartOf ch (sect ++ (q ++ bLF :: r)) part ↔ part = sect ++ (q ++ bLF :: r) := by
  have hno : ¬ ∃ sect' ls' endT rest, sect ++ (q ++ bLF :: r) = sect' ++ endT ++ rest ∧
      Lines ch sect' ls' ∧ LineEnd ch [] endT := by
    rintro ⟨sect', ls', endT, rest', he, hl', hend⟩
    rw [lineEnd_strict h hend] at he
    exact complete_not_bare h hl' hl hq hcr (by simpa [CRLF] using he.symm)
  have hno2 : ¬ ∃ sect' ls', sect ++ (q ++ bLF :: r) = sect' ++ [bCR] ∧ Lines ch sect' ls' := by
    rintro ⟨sect', ls', he, hl'⟩
    exact unfinished_not_bare h hl' hl lf_notin_cr hq hcr he.symm
  constructor
  · rintro (⟨sect', ls', endT, rest', he, hl', hend, rfl⟩ | ⟨_, ⟨sect', ls', he, hl', rfl⟩ |
      ⟨_, rfl⟩⟩)
    · exact absurd ⟨_, ls', endT, rest', he, hl', hend⟩ hno
    · exact absurd ⟨_, ls', he, hl'⟩ hno2
    · rfl
  · rintro rfl
    exact Or.inr ⟨hno, Or.inr ⟨hno2, rfl⟩⟩

theorem tooLarge_iff (b : BodyLimits) (part : Bytes) :
    tooLarge b part = true ↔
      part.length > b.maxTrailer ∨ FieldLineTooLong ch b.maxFieldLine part := by
  unfold tooLarge
  rw [Bool.or_eq_true, decide_eq_true_iff, fieldLineTooLongB_iff ch h.lf h.cr]

theorem trailerFold_inv {s : Bytes} (hf : TrailerFold ch s) :
    ∃ d sect ls rest, Framed ch s d (sect ++ bCR :: bLF :: rest) ∧ Lines ch sect ls ∧
      hasFoldB ls = true := by
  obtain ⟨tl, norms, hctl, hn, hx⟩ := hf
  obtain ⟨d, sect, rest, hfr, hl⟩ := (ctl_framed h).mp hctl
  exact ⟨d, sect, tl, rest, hfr, hl, (hasFoldB_iff ch h.cr tl).mpr ⟨norms, hn, hx⟩⟩

theorem trailerFold_mk {s d sect rest : Bytes} {ls : List Bytes}
    (hfr : Framed ch s d (sect ++ bCR :: bLF :: rest)) (hl : Lines ch sect ls)
    (hfo : hasFoldB ls = true) : TrailerFold ch s := by
  obtain ⟨norms, hn, hx⟩ := (hasFoldB_iff ch h.cr ls).mp hfo
  exact ⟨ls, norms, (ctl_framed h).mpr ⟨_, _, _, hfr, hl⟩, hn, hx⟩

theorem tooLarge_mk {b : BodyLimits} {s d t part : Bytes} (hfr : Framed ch s d t)
    (hp : PartOf ch t part) (hb : tooLarge b part = true) : TrailerTooLarge b ch s :=
  Or.inl ⟨part, ctp_framed.mpr ⟨d, t, hfr, hp⟩, (tooLarge_iff h b part).mp hb⟩

theorem tooLarge_inv (hfold : ch.obsFold = .reject) {b : BodyLimits} {s : Bytes}
    (hx : TrailerTooLarge b ch s) :
    ∃ d t, Framed ch s d t ∧
      ((∃ part, PartOf ch t part ∧ tooLarge b part = true) ∨
       ∃ sect ls rest ts, t = sect ++ bCR :: bLF :: rest ∧ Lines ch sect ls ∧
         parseFieldsStrict ls = some ts ∧ ¬ ∀ l ∈ ls, l.length ≤ b.maxFieldLine) := by
  rcases hx with ⟨part, hctp, hbig⟩ | ⟨tl, hctl, ⟨kept, logical, ts, hrf⟩, hall⟩
  · obtain ⟨d, t, hfr, hp⟩ := ctp_framed.mp hctp
    exact ⟨d, t, hfr, Or.inl ⟨part, hp, (tooLarge_iff h b part).mpr hbig⟩⟩
  · obtain ⟨d, sect, rest, hfr, hl⟩ := (ctl_framed h).mp hctl
    have hfa : ch.foldAllowed = false := by simp [Choices.foldAllowed, hfold]
    rw [hfa] at hrf hall
    have hnot := hall kept logical ts hrf
    obtain ⟨rfl, rfl, hs⟩ := (parseFieldsStrict_iff ch h false tl kept logical ts).mp hrf
    refine ⟨d, _, hfr, Or.inr ⟨sect, _, rest, ts, rfl, hl, hs, fun hle => hnot ?_⟩⟩
    intro l hm
    rcases List.mem_append.mp hm with hm | hm <;> exact hle l hm

end

end Http1Spec.Ref.ChunkedFacts
