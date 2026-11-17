import Http1Reference.ChunkedFacts5

/-!
# The answers of `trailerRun` and of the chunk reader (RFC 9112 7.1, 7.1.2)

What each answer of `trailerRun` says of the trailer octets, for a server and for
a client, and the cases of `chunkedRun` by what the chunks amount to: the content
limit passed at a chunk-size line, the last-chunk line reached, the chunks
unfinished, or the chunks broken.
-/

namespace Http1Spec.Ref.ChunkedFacts

set_option autoImplicit false

theorem strict_ok : StrictLines strictChoices := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- No further octets complete the trailer octets `t` to a section that decodes
with obs-fold replaced. -/
def NoGood (ch : Choices) (t : Bytes) : Prop :=
  ∀ ext sect' ls' rest', t ++ ext = sect' ++ bCR :: bLF :: rest' → Lines ch sect' ls' →
    trailerLinesOk false ls' = false

/-- No further octets complete `t` to a section that decodes with no obs-fold. -/
def NoGoodS (ch : Choices) (t : Bytes) : Prop :=
  ∀ ext sect' ls' rest', t ++ ext = sect' ++ bCR :: bLF :: rest' → Lines ch sect' ls' →
    parseFieldsStrict ls' = none

/-- `t` does not start with a complete section that holds an obs-fold. -/
def NoFold (ch : Choices) (t : Bytes) : Prop :=
  ∀ sect ls rest, t = sect ++ bCR :: bLF :: rest → Lines ch sect ls → hasFoldB ls = false

/-- Some further octets complete `t` to a section that decodes with obs-fold
replaced. -/
def Good (ch : Choices) (t : Bytes) : Prop :=
  ∃ ext sect' ls' rest', t ++ ext = sect' ++ bCR :: bLF :: rest' ∧ Lines ch sect' ls' ∧
    trailerLinesOk false ls' = true

theorem fold_none_of_bad {ls : List Bytes} (hb : trailerLinesOk false ls = false) :
    parseFieldsFold ls = none := by
  have := parseFieldsFold_isSome ls
  rw [hb] at this
  cases hp : parseFieldsFold ls with
  | none => rfl
  | some x =>
    rw [hp] at this
    cases this

theorem strict_none_of_bad {ls : List Bytes} (hb : trailerLinesOk false ls = false) :
    parseFieldsStrict ls = none := by
  cases hp : parseFieldsStrict ls with
  | none => rfl
  | some fs =>
    have := parseFieldsFold_of_strict ls fs hp
    rw [fold_none_of_bad hb] at this
    cases this

/-! ## The answers of `trailerRun` -/

theorem trailerRun_content (server : Bool) (b : BodyLimits) (c t : Bytes) :
    (trailerRun server b c t).content = c := by
  unfold trailerRun
  dsimp only
  repeat' split
  all_goals rfl

section
variable {ch : Choices} (h : StrictLines ch)
include h

theorem trailerRun_more {server : Bool} {b : BodyLimits} {c t c' : Bytes}
    (hr : trailerRun server b c t = .more c') :
    c = c' ∧ ∃ sect ls tail, t = sect ++ tail ∧ Lines ch sect ls ∧ bLF ∉ tail ∧
      trailerLinesOk false ls = true ∧ trailerTailOk (!ls.isEmpty) tail = true := by
  rcases lines_cases ch _ t (Nat.le_refl _) with ⟨sect, ls, rest, rfl, hl⟩ |
    ⟨sect, ls, tail, rfl, hl, ht⟩ | ⟨sect, ls, q, r, rfl, hl, hq, hcr⟩
  · cases server with
    | false =>
      rw [tr_complete_client h hl] at hr
      split at hr
      · split at hr <;> cases hr
      · cases hr
    | true =>
      rw [tr_complete_server h hl] at hr
      split at hr
      · cases hr
      · split at hr
        · cases hr
        · split at hr <;> cases hr
  · cases server with
    | false =>
      rw [tr_unf_client h hl ht] at hr
      split at hr
      · rename_i hok
        split at hr
        · cases hr
        · cases hr
          rw [Bool.and_eq_true] at hok
          exact ⟨rfl, sect, ls, tail, rfl, hl, ht, hok.1, hok.2⟩
      · cases hr
    | true =>
      rw [tr_unf_server h hl ht] at hr
      split at hr
      · cases hr
      · split at hr
        · rename_i hok
          cases hr
          rw [Bool.and_eq_true] at hok
          exact ⟨rfl, sect, ls, tail, rfl, hl, ht, hok.1, hok.2⟩
        · cases hr
  · cases server with
    | false =>
      rw [tr_bare_client h hl hq hcr] at hr
      cases hr
    | true =>
      rw [tr_bare_server h hl hq hcr] at hr
      split at hr <;> cases hr

theorem trailerRun_done {server : Bool} {b : BodyLimits} {c t c' rest : Bytes} {ts : List Field}
    (hr : trailerRun server b c t = .done c' ts rest) :
    c = c' ∧ ∃ sect ls, t = sect ++ bCR :: bLF :: rest ∧ Lines ch sect ls ∧
      tooLarge b sect = false ∧
      match server with
      | false => parseFieldsFold ls = some ts
      | true => hasFoldB ls = false ∧ parseFieldsStrict ls = some ts := by
  rcases lines_cases ch _ t (Nat.le_refl _) with ⟨sect, ls, rest0, rfl, hl⟩ |
    ⟨sect, ls, tail, rfl, hl, ht⟩ | ⟨sect, ls, q, r, rfl, hl, hq, hcr⟩
  · cases server with
    | false =>
      rw [tr_complete_client h hl] at hr
      cases hp : parseFieldsFold ls with
      | none =>
        rw [hp] at hr
        cases hr
      | some ts' =>
        rw [hp] at hr
        by_cases hbig : tooLarge b sect = true
        · have hr : (if tooLarge b sect = true then ChunkRun.broken c .trailerTooLarge
              else .done c ts' rest0) = .done c' ts rest := hr
          rw [ite_eq_left hbig] at hr
          cases hr
        · have hr : (if tooLarge b sect = true then ChunkRun.broken c .trailerTooLarge
              else .done c ts' rest0) = .done c' ts rest := hr
          rw [ite_eq_right hbig] at hr
          cases hr
          exact ⟨rfl, sect, ls, rfl, hl, by simpa using hbig, hp⟩
    | true =>
      rw [tr_complete_server h hl] at hr
      by_cases hf : hasFoldB ls = true
      · rw [ite_eq_left hf] at hr
        cases hr
      · rw [ite_eq_right hf] at hr
        by_cases hbig : tooLarge b sect = true
        · rw [ite_eq_left hbig] at hr
          cases hr
        · rw [ite_eq_right hbig] at hr
          cases hp : parseFieldsStrict ls with
          | none =>
            rw [hp] at hr
            cases hr
          | some ts' =>
            rw [hp] at hr
            cases hr
            exact ⟨rfl, sect, ls, rfl, hl, by simpa using hbig, by simpa using hf, hp⟩
  · cases server with
    | false =>
      rw [tr_unf_client h hl ht] at hr
      split at hr
      · split at hr <;> cases hr
      · cases hr
    | true =>
      rw [tr_unf_server h hl ht] at hr
      split at hr
      · cases hr
      · split at hr <;> cases hr
  · cases server with
    | false =>
      rw [tr_bare_client h hl hq hcr] at hr
      cases hr
    | true =>
      rw [tr_bare_server h hl hq hcr] at hr
      split at hr <;> cases hr

theorem trailerRun_done_append {server : Bool} {b : BodyLimits} {c t c' rest : Bytes}
    {ts : List Field} (hr : trailerRun server b c t = .done c' ts rest) (x : Bytes) :
    trailerRun server b c (t ++ x) = .done c' ts (rest ++ x) := by
  obtain ⟨hc, sect, ls, ht, hl, hbig, hm⟩ := trailerRun_done h hr
  subst hc ht
  have e : sect ++ bCR :: bLF :: rest ++ x = sect ++ bCR :: bLF :: (rest ++ x) := by simp
  rw [e]
  cases server with
  | false =>
    have hm : parseFieldsFold ls = some ts := hm
    have := tr_complete_client h hl b c (rest ++ x)
    rw [hm, hbig] at this
    exact this
  | true =>
    obtain ⟨h1, h3⟩ : hasFoldB ls = false ∧ parseFieldsStrict ls = some ts := hm
    have := tr_complete_server h hl b c (rest ++ x)
    rw [h1, hbig, h3] at this
    exact this

/-- A client's broken trailer section: malformed for good, or over the limits and
still completable. -/
theorem trailerRun_broken_client {b : BodyLimits} {c t c' : Bytes} {e : RequestError}
    (hr : trailerRun false b c t = .broken c' e) :
    c = c' ∧
      ((e = .badChunked ∧ NoGood ch t ∧
          ∀ x, trailerRun false b c (t ++ x) = .broken c .badChunked) ∨
       (e = .trailerTooLarge ∧ Good ch t)) := by
  rcases lines_cases ch _ t (Nat.le_refl _) with ⟨sect, ls, rest, rfl, hl⟩ |
    ⟨sect, ls, tail, rfl, hl, ht⟩ | ⟨sect, ls, q, r, rfl, hl, hq, hcr⟩
  · rw [tr_complete_client h hl] at hr
    cases hp : parseFieldsFold ls with
    | some ts =>
      rw [hp] at hr
      have hr : (if tooLarge b sect = true then ChunkRun.broken c .trailerTooLarge
          else .done c ts rest) = .broken c' e := hr
      by_cases hbig : tooLarge b sect = true
      · rw [ite_eq_left hbig] at hr
        cases hr
        refine ⟨rfl, Or.inr ⟨rfl, [], sect, ls, rest, by simp, hl, ?_⟩⟩
        rw [← parseFieldsFold_isSome, hp]
        rfl
      · rw [ite_eq_right hbig] at hr
        cases hr
    | none =>
      rw [hp] at hr
      cases hr
      refine ⟨rfl, Or.inl ⟨rfl, ?_, ?_⟩⟩
      · intro ext sect' ls' rest' he hl'
        obtain ⟨_, hls, _⟩ := complete_unique h hl hl' (by simpa using he)
        subst hls
        have := parseFieldsFold_isSome ls
        rw [hp] at this
        exact this.symm
      · intro x
        have e : sect ++ bCR :: bLF :: rest ++ x = sect ++ bCR :: bLF :: (rest ++ x) := by simp
        have := tr_complete_client h hl b c (rest ++ x)
        rw [hp] at this
        rw [e]
        exact this
  · rw [tr_unf_client h hl ht] at hr
    by_cases hok : (trailerLinesOk false ls && trailerTailOk (!ls.isEmpty) tail) = true
    · rw [ite_eq_left hok] at hr
      by_cases hbig : tooLarge b (unfPart sect tail) = true
      · rw [ite_eq_left hbig] at hr
        cases hr
        rw [Bool.and_eq_true] at hok
        obtain ⟨ext, sect', ls', he, hl', hok'⟩ := trailer_extend hl hok.1 hok.2
        exact ⟨rfl, Or.inr ⟨rfl, ext, sect', ls', [], he, hl', hok'⟩⟩
      · rw [ite_eq_right hbig] at hr
        cases hr
    · rw [ite_eq_right hok] at hr
      cases hr
      have hbad : ¬ (trailerLinesOk false ls = true ∧
          trailerTailOk (!ls.isEmpty) tail = true) :=
        fun ⟨h1, h2⟩ => hok (by rw [h1, h2]; rfl)
      refine ⟨rfl, Or.inl ⟨rfl,
        fun ext sect' ls' rest' he hl' => trailer_bad_complete h hl ht hbad hl' he, ?_⟩⟩
      intro x
      rcases lines_cases ch _ (sect ++ tail ++ x) (Nat.le_refl _) with
        ⟨sect', ls', rest', he, hl'⟩ | ⟨sect', ls', tail', he, hl', ht'⟩ |
        ⟨sect', ls', q, r, he, hl', hq, hcr⟩
      · have := tr_complete_client h hl' b c rest'
        rw [fold_none_of_bad (trailer_bad_complete h hl ht hbad hl' he)] at this
        rw [he]
        exact this
      · have hb' := trailer_bad_unfinished h hl ht hbad hl' ht' he
        rw [he, tr_unf_client h hl' ht', ite_eq_right (fun hok' => hb' (by
          rw [Bool.and_eq_true] at hok'
          exact hok'))]
      · rw [he, tr_bare_client h hl' hq hcr]
  · rw [tr_bare_client h hl hq hcr] at hr
    cases hr
    refine ⟨rfl, Or.inl ⟨rfl, ?_, ?_⟩⟩
    · intro ext sect' ls' rest' he hl'
      exact (complete_not_bare h hl' hl hq hcr (r := r ++ ext) (by rw [← he]; simp)).elim
    · intro x
      have e : sect ++ (q ++ bLF :: r) ++ x = sect ++ (q ++ bLF :: (r ++ x)) := by simp
      rw [e, tr_bare_client h hl hq hcr]

/-- A server's broken trailer section. -/
theorem trailerRun_broken_server {b : BodyLimits} {c t c' : Bytes} {e : RequestError}
    (hr : trailerRun true b c t = .broken c' e) :
    c = c' ∧
      ((e = .obsFold ∧ ∃ sect ls rest, t = sect ++ bCR :: bLF :: rest ∧ Lines ch sect ls ∧
          hasFoldB ls = true) ∨
       (e = .trailerTooLarge ∧ NoFold ch t ∧ ∃ part, PartOf ch t part ∧ tooLarge b part = true) ∨
       (e = .badChunked ∧ NoFold ch t ∧ NoGoodS ch t ∧
          ∀ part, PartOf ch t part → tooLarge b part = false)) := by
  rcases lines_cases ch _ t (Nat.le_refl _) with ⟨sect, ls, rest, rfl, hl⟩ |
    ⟨sect, ls, tail, rfl, hl, ht⟩ | ⟨sect, ls, q, r, rfl, hl, hq, hcr⟩
  · rw [tr_complete_server h hl] at hr
    by_cases hf : hasFoldB ls = true
    · rw [ite_eq_left hf] at hr
      cases hr
      exact ⟨rfl, Or.inl ⟨rfl, sect, ls, rest, rfl, hl, hf⟩⟩
    · rw [ite_eq_right hf] at hr
      have hf : hasFoldB ls = false := by simpa using hf
      have hnf : NoFold ch (sect ++ bCR :: bLF :: rest) := by
        intro sect' ls' rest' he hl'
        obtain ⟨_, hls, _⟩ := complete_unique h hl hl' he
        subst hls
        exact hf
      by_cases hbig : tooLarge b sect = true
      · rw [ite_eq_left hbig] at hr
        cases hr
        exact ⟨rfl, Or.inr (Or.inl ⟨rfl, hnf, sect, (partOf_complete h hl rest sect).mpr rfl, hbig⟩)⟩
      · rw [ite_eq_right hbig] at hr
        have hbig : tooLarge b sect = false := by simpa using hbig
        cases hp : parseFieldsStrict ls with
        | some ts =>
          rw [hp] at hr
          cases hr
        | none =>
          rw [hp] at hr
          cases hr
          refine ⟨rfl, Or.inr (Or.inr ⟨rfl, hnf, ?_, ?_⟩)⟩
          · intro ext sect' ls' rest' he hl'
            obtain ⟨_, hls, _⟩ := complete_unique h hl hl' (by simpa using he)
            subst hls
            exact hp
          · intro part hpart
            rw [(partOf_complete h hl rest part).mp hpart]
            exact hbig
  · have hnf : NoFold ch (sect ++ tail) := by
      intro sect' ls' rest' he hl'
      exact (complete_not_unfinished h hl' hl ht he.symm).elim
    rw [tr_unf_server h hl ht] at hr
    by_cases hbig : tooLarge b (unfPart sect tail) = true
    · rw [ite_eq_left hbig] at hr
      cases hr
      exact ⟨rfl, Or.inr (Or.inl ⟨rfl, hnf, _, (partOf_unf h hl ht _).mpr rfl, hbig⟩)⟩
    · rw [ite_eq_right hbig] at hr
      have hbig : tooLarge b (unfPart sect tail) = false := by simpa using hbig
      split at hr
      · cases hr
      · rename_i hok
        cases hr
        have hbad : ¬ (trailerLinesOk false ls = true ∧
            trailerTailOk (!ls.isEmpty) tail = true) :=
          fun ⟨h1, h2⟩ => hok (by rw [h1, h2]; rfl)
        refine ⟨rfl, Or.inr (Or.inr ⟨rfl, hnf, ?_, ?_⟩)⟩
        · intro ext sect' ls' rest' he hl'
          exact strict_none_of_bad (trailer_bad_complete h hl ht hbad hl' he)
        · intro part hpart
          rw [(partOf_unf h hl ht part).mp hpart]
          exact hbig
  · have hnf : NoFold ch (sect ++ (q ++ bLF :: r)) := by
      intro sect' ls' rest' he hl'
      exact (complete_not_bare h hl' hl hq hcr he.symm).elim
    rw [tr_bare_server h hl hq hcr] at hr
    by_cases hbig : tooLarge b (sect ++ (q ++ bLF :: r)) = true
    · rw [ite_eq_left hbig] at hr
      cases hr
      exact ⟨rfl, Or.inr (Or.inl ⟨rfl, hnf, _, (partOf_bare h hl hq hcr r _).mpr rfl, hbig⟩)⟩
    · rw [ite_eq_right hbig] at hr
      have hbig : tooLarge b (sect ++ (q ++ bLF :: r)) = false := by simpa using hbig
      cases hr
      refine ⟨rfl, Or.inr (Or.inr ⟨rfl, hnf, ?_, ?_⟩)⟩
      · intro ext sect' ls' rest' he hl'
        exact (complete_not_bare h hl' hl hq hcr (r := r ++ ext) (by rw [← he]; simp)).elim
      · intro part hpart
        rw [(partOf_bare h hl hq hcr r part).mp hpart]
        exact hbig

/-! ## The reader's answer, by what the chunks amount to -/

theorem run_cases (server : Bool) (b : BodyLimits) (s : Bytes) :
    Trip ch b [] s ∨
    (fr (some b) [] s = fr none [] s ∧
      ((∃ d t, Framed ch s d t ∧ Interface.ChunkContentPrefix ch s d ∧
          fr none [] s = .trailer d t ∧ chunkedRun server b s = trailerRun server b d t) ∨
       (∃ d, Interface.ChunkContentPrefix ch s d ∧
          (∃ ext d', Framed ch (s ++ ext) d' [bCR, bLF]) ∧
          fr none [] s = .more d ∧ chunkedRun server b s = .more d) ∨
       (∃ d, Interface.ChunkContentPrefix ch s d ∧ fr none [] s = .broken d .badChunked ∧
          chunkedRun server b s = .broken d .badChunked))) := by
  rcases trip_or h b s.length s [] (Nat.le_refl _) with ht | heq
  · exact Or.inl ht
  · refine Or.inr ⟨heq, ?_⟩
    have ok := frame_ok h s.length s [] (Nat.le_refl _)
    have hrun : chunkedRun server b s = (fr none [] s).fin server b := by
      rw [chunkedRun_frame, heq]
    cases hF : fr none [] s with
    | trailer c' t =>
      rw [hF] at ok hrun
      obtain ⟨d, hc, hfr, hpre⟩ := ok
      have hc : c' = d := by simpa using hc
      subst hc
      exact Or.inl ⟨c', t, hfr, hpre, rfl, hrun⟩
    | more c' =>
      rw [hF] at ok hrun
      obtain ⟨d, hc, hpre, hext⟩ := ok
      have hc : c' = d := by simpa using hc
      subst hc
      exact Or.inr (Or.inl ⟨c', hpre, hext, rfl, hrun⟩)
    | broken c' e =>
      rw [hF] at ok hrun
      obtain ⟨he, d, hc, hpre⟩ := ok
      have hc : c' = d := by simpa using hc
      subst hc he
      exact Or.inr (Or.inr ⟨c', hpre, rfl, hrun⟩)

theorem broken_of_fr {s d : Bytes} {e : RequestError} (hF : fr none [] s = .broken d e)
    (f : Bool) : ChunkedBroken ch f s := by
  intro hx
  obtain ⟨ext, cb, rest, tlen, hrc⟩ := hx
  obtain ⟨sect, tl, hf', _⟩ := recv_framed h hrc
  have a := framed_fr h hf' []
  have g := fr_append none ext s.length s [] (Nat.le_refl _)
  rw [hF] at g
  have g : fr none [] (s ++ ext) = Frame.broken d e := g
  rw [g] at a
  cases a

theorem no_framed {s : Bytes} {F : Frame} (hF : fr none [] s = F)
    (hnt : ∀ d t, F ≠ .trailer d t) : ¬ ∃ d t, Framed ch s d t := by
  rintro ⟨d, t, hf⟩
  have := framed_fr h hf []
  rw [hF] at this
  exact hnt _ _ this

theorem broken_of_noGood {s d t : Bytes} (hfr : Framed ch s d t) (hng : NoGood ch t) :
    ChunkedBroken ch true s := by
  intro hx
  obtain ⟨ext, cb, rest, tlen, hrc⟩ := hx
  obtain ⟨sect, tl, hf', hl, hfs, _⟩ := recv_framed h hrc
  obtain ⟨_, ht⟩ := framed_unique h (framed_append hfr ext) hf'
  have hbad := hng ext sect tl rest ht hl
  obtain ⟨fs0, h0, _⟩ := parseFieldsFold_complete ch h false tl _ hfs
  rw [fold_none_of_bad hbad] at h0
  cases h0

theorem recv_of_good {s d t : Bytes} (hfr : Framed ch s d t) (hg : Good ch t) :
    ∃ ext cb rest tlen, RecvChunked ch true (s ++ ext) cb rest tlen := by
  obtain ⟨ext, sect', ls', rest', he, hl', hok'⟩ := hg
  have hs : (parseFieldsFold ls').isSome = true := by
    rw [parseFieldsFold_isSome]
    exact hok'
  obtain ⟨fs, hfs⟩ := Option.isSome_iff_exists.mp hs
  have hfe := framed_append hfr ext
  rw [he] at hfe
  obtain ⟨cb, hrc, _, _⟩ := framed_recv hfe hl' (parseFieldsFold_sound ch h false ls' fs hfs)
  exact ⟨ext, cb, rest', _, hrc⟩

theorem brokenS_of_noGood {s d t : Bytes} (hfr : Framed ch s d t) (hng : NoGoodS ch t) :
    ChunkedBroken ch false s := by
  intro hx
  obtain ⟨ext, cb, rest, tlen, hrc⟩ := hx
  obtain ⟨sect, tl, hf', hl, hfs, _⟩ := recv_framed h hrc
  obtain ⟨_, ht⟩ := framed_unique h (framed_append hfr ext) hf'
  have hbad := hng ext sect tl rest ht hl
  rw [(recvFieldSection_strict_iff ch h false tl _).mp hfs] at hbad
  cases hbad

theorem notFold {s d t : Bytes} (hfr : Framed ch s d t) (hnf : NoFold ch t) :
    ¬ TrailerFold ch s := by
  intro hf
  obtain ⟨d', sect, ls, rest, hf', hl, hfo⟩ := trailerFold_inv h hf
  obtain ⟨_, he⟩ := framed_unique h hfr hf'
  rw [hnf sect ls rest he hl] at hfo
  cases hfo

/-- The content limit passed at a chunk-size line: what holds of the octets up to
the end of that line (`seen`). They are not the start of a complete body yet,
they can be completed, and every completion carries more content than the
limit. -/
theorem trip_facts {b : BodyLimits} {s : Bytes} (ht : Trip ch b [] s) :
    ∃ seen C, seen <+: s ∧ fr (some b) [] s = .broken C .contentTooLarge ∧
      fr (some b) [] seen = .broken C .contentTooLarge ∧
      Interface.ChunkContentPrefix ch seen C ∧ Interface.ChunkContentPrefix ch s C ∧
      (¬ ∃ d t, Framed ch seen d t) ∧
      (∀ f, ∃ ext cb rest tlen, RecvChunked ch f (seen ++ ext) cb rest tlen) ∧
      ∀ f ext cb rest tlen, RecvChunked ch f (seen ++ ext) cb rest tlen →
        cb.content.length > b.maxContent := by
  obtain ⟨parts, chunks, raw, size, exts, tail, hs, hp, hraw, hpr, hz, hlim, h1, h2⟩ := ht
  have hseen : fr none [] (concat parts ++ (raw ++ [bCR, bLF])) =
      .more ([] ++ concat (chunks.map (·.data))) := by
    rw [fr_skip h hp, fr_short none _ hraw hpr hz rfl (Nat.zero_le _)]
    simp
  refine ⟨concat parts ++ (raw ++ [bCR, bLF]), [] ++ concat (chunks.map (·.data)),
    ⟨tail, by rw [hs]; simp⟩, h1, h2, ?_, ?_, no_framed h hseen (fun _ _ e => by cases e), ?_, ?_⟩
  · have := ccp_parts hp (Interface.ChunkContentPrefix.empty (ch := ch) (raw ++ [bCR, bLF]))
    simpa using this
  · have := ccp_parts hp
      (Interface.ChunkContentPrefix.empty (ch := ch) (raw ++ bCR :: bLF :: tail))
    rw [hs]
    simpa using this
  · intro f
    obtain ⟨ext, d, hfe⟩ := data_completes h (r := []) hraw hpr hz (Nat.zero_le _)
    have hfp := framed_parts hp hfe
    have hfp' : Framed ch (concat parts ++ (raw ++ [bCR, bLF]) ++ ext)
        (concat (chunks.map (·.data)) ++ d) ([] ++ bCR :: bLF :: []) := by
      simpa [List.append_assoc] using hfp
    obtain ⟨cb, hrc, _, _⟩ := framed_recv hfp' Lines.nil (nil_section ch f)
    exact ⟨ext, cb, [], _, hrc⟩
  · intro f ext cb rest tlen hrc
    obtain ⟨sect, tl, hf', _⟩ := recv_framed h hrc
    have a := framed_fr h hf' []
    have e1 : concat parts ++ (raw ++ [bCR, bLF]) ++ ext =
        concat parts ++ (raw ++ bCR :: bLF :: ext) := by simp
    rw [e1, fr_skip h hp] at a
    rcases data_cases ext size with hr2 | ⟨d, x, hr2, hd⟩ | ⟨d, x, y, r', hr2, hd⟩
    · rw [fr_short none _ hraw hpr hz rfl hr2] at a
      cases a
    · subst hr2
      rw [fr_cr none _ hraw hpr hz rfl hd] at a
      split at a <;> cases a
    · subst hr2
      by_cases hxy : (x == bCR && y == bLF) = true
      · obtain ⟨rfl, rfl⟩ : x = bCR ∧ y = bLF := by simpa using hxy
        rw [fr_chunk none _ hraw hpr hz rfl hd] at a
        have pre := fr_content none _ r' ([] ++ concat (chunks.map (·.data)) ++ d)
          (Nat.le_refl _)
        rw [a] at pre
        have hle := pre.length_le
        simp [Frame.content] at hle hlim
        omega
      · have hxy : (x == bCR && y == bLF) = false := by simpa using hxy
        rw [fr_bad_end none _ hraw hpr hz rfl hd hxy] at a
        cases a

end

end Http1Spec.Ref.ChunkedFacts
