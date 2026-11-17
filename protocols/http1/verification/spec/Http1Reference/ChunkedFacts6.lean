import Http1Reference.ChunkedFacts5

/-!
# What each answer of `chunkedRun` means (RFC 9112 7.1, 7.1.2)

The proofs of the theorems stated in `Chunked.lean`.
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

theorem trailerRun_content (lim : Option BodyLimits) (c t : Bytes) :
    (trailerRun lim c t).content = c := by
  unfold trailerRun
  dsimp only
  repeat' split
  all_goals rfl

section
variable {ch : Choices} (h : StrictLines ch)
include h

theorem trailerRun_more {lim : Option BodyLimits} {c t c' : Bytes}
    (hr : trailerRun lim c t = .more c') :
    c = c' ∧ ∃ sect ls tail, t = sect ++ tail ∧ Lines ch sect ls ∧ bLF ∉ tail ∧
      trailerLinesOk false ls = true ∧ trailerTailOk (!ls.isEmpty) tail = true := by
  rcases lines_cases ch _ t (Nat.le_refl _) with ⟨sect, ls, rest, rfl, hl⟩ |
    ⟨sect, ls, tail, rfl, hl, ht⟩ | ⟨sect, ls, q, r, rfl, hl, hq, hcr⟩
  · cases lim with
    | none =>
      rw [tr_complete_none h hl] at hr
      split at hr <;> cases hr
    | some b =>
      rw [tr_complete_some h hl] at hr
      split at hr
      · cases hr
      · split at hr
        · cases hr
        · split at hr <;> cases hr
  · cases lim with
    | none =>
      rw [tr_unf_none h hl ht] at hr
      split at hr
      · rename_i hok
        cases hr
        rw [Bool.and_eq_true] at hok
        exact ⟨rfl, sect, ls, tail, rfl, hl, ht, hok.1, hok.2⟩
      · cases hr
    | some b =>
      rw [tr_unf_some h hl ht] at hr
      split at hr
      · cases hr
      · split at hr
        · rename_i hok
          cases hr
          rw [Bool.and_eq_true] at hok
          exact ⟨rfl, sect, ls, tail, rfl, hl, ht, hok.1, hok.2⟩
        · cases hr
  · cases lim with
    | none =>
      rw [tr_bare_none h hl hq hcr] at hr
      cases hr
    | some b =>
      rw [tr_bare_some h hl hq hcr] at hr
      split at hr <;> cases hr

theorem trailerRun_done {lim : Option BodyLimits} {c t c' rest : Bytes} {ts : List Field}
    (hr : trailerRun lim c t = .done c' ts rest) :
    c = c' ∧ ∃ sect ls, t = sect ++ bCR :: bLF :: rest ∧ Lines ch sect ls ∧
      match lim with
      | none => parseFieldsFold ls = some ts
      | some b => hasFoldB ls = false ∧ tooLarge b sect = false ∧ parseFieldsStrict ls = some ts := by
  rcases lines_cases ch _ t (Nat.le_refl _) with ⟨sect, ls, rest0, rfl, hl⟩ |
    ⟨sect, ls, tail, rfl, hl, ht⟩ | ⟨sect, ls, q, r, rfl, hl, hq, hcr⟩
  · cases lim with
    | none =>
      rw [tr_complete_none h hl] at hr
      cases hp : parseFieldsFold ls with
      | none =>
        rw [hp] at hr
        cases hr
      | some ts' =>
        rw [hp] at hr
        cases hr
        exact ⟨rfl, sect, ls, rfl, hl, hp⟩
    | some b =>
      rw [tr_complete_some h hl] at hr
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
            exact ⟨rfl, sect, ls, rfl, hl, by simpa using hf, by simpa using hbig, hp⟩
  · cases lim with
    | none =>
      rw [tr_unf_none h hl ht] at hr
      split at hr <;> cases hr
    | some b =>
      rw [tr_unf_some h hl ht] at hr
      split at hr
      · cases hr
      · split at hr <;> cases hr
  · cases lim with
    | none =>
      rw [tr_bare_none h hl hq hcr] at hr
      cases hr
    | some b =>
      rw [tr_bare_some h hl hq hcr] at hr
      split at hr <;> cases hr

theorem trailerRun_done_append {lim : Option BodyLimits} {c t c' rest : Bytes} {ts : List Field}
    (hr : trailerRun lim c t = .done c' ts rest) (x : Bytes) :
    trailerRun lim c (t ++ x) = .done c' ts (rest ++ x) := by
  obtain ⟨hc, sect, ls, ht, hl, hm⟩ := trailerRun_done h hr
  subst hc ht
  have e : sect ++ bCR :: bLF :: rest ++ x = sect ++ bCR :: bLF :: (rest ++ x) := by simp
  rw [e]
  cases lim with
  | none =>
    have hm : parseFieldsFold ls = some ts := hm
    rw [tr_complete_none h hl, hm]
  | some b =>
    obtain ⟨h1, h2, h3⟩ : hasFoldB ls = false ∧ tooLarge b sect = false ∧
      parseFieldsStrict ls = some ts := hm
    rw [tr_complete_some h hl, h1, h2, h3]
    rfl

/-- A client's broken trailer section. -/
theorem trailerRun_broken_none {c t c' : Bytes} {e : RequestError}
    (hr : trailerRun none c t = .broken c' e) :
    c = c' ∧ e = .badChunked ∧ NoGood ch t ∧
      ∀ x, trailerRun none c (t ++ x) = .broken c .badChunked := by
  rcases lines_cases ch _ t (Nat.le_refl _) with ⟨sect, ls, rest, rfl, hl⟩ |
    ⟨sect, ls, tail, rfl, hl, ht⟩ | ⟨sect, ls, q, r, rfl, hl, hq, hcr⟩
  · rw [tr_complete_none h hl] at hr
    cases hp : parseFieldsFold ls with
    | some ts =>
      rw [hp] at hr
      cases hr
    | none =>
      rw [hp] at hr
      cases hr
      refine ⟨rfl, rfl, ?_, ?_⟩
      · intro ext sect' ls' rest' he hl'
        obtain ⟨_, hls, _⟩ := complete_unique h hl hl' (by simpa using he)
        subst hls
        have := parseFieldsFold_isSome ls
        rw [hp] at this
        exact this.symm
      · intro x
        have e : sect ++ bCR :: bLF :: rest ++ x = sect ++ bCR :: bLF :: (rest ++ x) := by simp
        rw [e, tr_complete_none h hl, hp]
  · rw [tr_unf_none h hl ht] at hr
    split at hr
    · cases hr
    · rename_i hok
      cases hr
      have hbad : ¬ (trailerLinesOk false ls = true ∧
          trailerTailOk (!ls.isEmpty) tail = true) :=
        fun ⟨h1, h2⟩ => hok (by rw [h1, h2]; rfl)
      refine ⟨rfl, rfl, fun ext sect' ls' rest' he hl' => trailer_bad_complete h hl ht hbad hl' he,
        ?_⟩
      intro x
      rcases lines_cases ch _ (sect ++ tail ++ x) (Nat.le_refl _) with ⟨sect', ls', rest', he, hl'⟩ |
        ⟨sect', ls', tail', he, hl', ht'⟩ | ⟨sect', ls', q, r, he, hl', hq, hcr⟩
      · rw [he, tr_complete_none h hl',
          fold_none_of_bad (trailer_bad_complete h hl ht hbad hl' he)]
      · have hb' := trailer_bad_unfinished h hl ht hbad hl' ht' he
        rw [he, tr_unf_none h hl' ht', ite_eq_right (fun hok' => hb' (by
          rw [Bool.and_eq_true] at hok'
          exact hok'))]
      · rw [he, tr_bare_none h hl' hq hcr]
  · rw [tr_bare_none h hl hq hcr] at hr
    cases hr
    refine ⟨rfl, rfl, ?_, ?_⟩
    · intro ext sect' ls' rest' he hl'
      exact (complete_not_bare h hl' hl hq hcr (r := r ++ ext) (by rw [← he]; simp)).elim
    · intro x
      have e : sect ++ (q ++ bLF :: r) ++ x = sect ++ (q ++ bLF :: (r ++ x)) := by simp
      rw [e, tr_bare_none h hl hq hcr]

/-- A server's broken trailer section. -/
theorem trailerRun_broken_some {b : BodyLimits} {c t c' : Bytes} {e : RequestError}
    (hr : trailerRun (some b) c t = .broken c' e) :
    c = c' ∧
      ((e = .obsFold ∧ ∃ sect ls rest, t = sect ++ bCR :: bLF :: rest ∧ Lines ch sect ls ∧
          hasFoldB ls = true) ∨
       (e = .trailerTooLarge ∧ NoFold ch t ∧ ∃ part, PartOf ch t part ∧ tooLarge b part = true) ∨
       (e = .badChunked ∧ NoFold ch t ∧ NoGoodS ch t ∧
          ∀ part, PartOf ch t part → tooLarge b part = false)) := by
  rcases lines_cases ch _ t (Nat.le_refl _) with ⟨sect, ls, rest, rfl, hl⟩ |
    ⟨sect, ls, tail, rfl, hl, ht⟩ | ⟨sect, ls, q, r, rfl, hl, hq, hcr⟩
  · rw [tr_complete_some h hl] at hr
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
    rw [tr_unf_some h hl ht] at hr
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
    rw [tr_bare_some h hl hq hcr] at hr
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

theorem run_cases (lim : Option BodyLimits) (s : Bytes) :
    (∃ b, lim = some b ∧ Trip ch b [] s) ∨
    (fr lim [] s = fr none [] s ∧
      ((∃ d t, Framed ch s d t ∧ Interface.ChunkContentPrefix ch s d ∧
          fr none [] s = .trailer d t ∧ chunkedRun lim s = trailerRun lim d t) ∨
       (∃ d, Interface.ChunkContentPrefix ch s d ∧
          (∃ ext d', Framed ch (s ++ ext) d' [bCR, bLF]) ∧
          fr none [] s = .more d ∧ chunkedRun lim s = .more d) ∨
       (∃ d, Interface.ChunkContentPrefix ch s d ∧ fr none [] s = .broken d .badChunked ∧
          chunkedRun lim s = .broken d .badChunked))) := by
  have hq : (∃ b, lim = some b ∧ Trip ch b [] s) ∨ fr lim [] s = fr none [] s := by
    cases lim with
    | none => exact Or.inr rfl
    | some b =>
      rcases trip_or h b s.length s [] (Nat.le_refl _) with ht | he
      · exact Or.inl ⟨b, rfl, ht⟩
      · exact Or.inr he
  rcases hq with ht | heq
  · exact Or.inl ht
  · refine Or.inr ⟨heq, ?_⟩
    have ok := frame_ok h s.length s [] (Nat.le_refl _)
    have hrun : chunkedRun lim s = (fr none [] s).fin lim := by rw [chunkedRun_frame, heq]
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

/-! ## The theorems -/

theorem recvChunked_unique {f f' : Bool} {s rest rest' : Bytes} {cb cb' : ChunkedBody}
    {tlen tlen' : Nat} (h1 : RecvChunked ch f s cb rest tlen)
    (h2 : RecvChunked ch f' s cb' rest' tlen') :
    cb.content = cb'.content ∧ rest = rest' ∧ tlen = tlen' := by
  obtain ⟨sect, tl, hf, hl, _, hlen⟩ := recv_framed h h1
  obtain ⟨sect', tl', hf', hl', _, hlen'⟩ := recv_framed h h2
  obtain ⟨hd, ht⟩ := framed_unique h hf hf'
  obtain ⟨hs, _, hr⟩ := complete_unique h hl hl' ht
  exact ⟨hd, hr, by rw [← hlen, ← hlen', hs]⟩

theorem chunkedRun_done_client (s c rest : Bytes) (ts : List Field)
    (hr : chunkedRun none s = .done c ts rest) :
    ∃ cb tlen, RecvChunked ch true s cb rest tlen ∧ cb.content = c ∧ cb.trailers = ts := by
  rcases run_cases h none s with ⟨b, hb, _⟩ |
    ⟨_, ⟨d, t, hfr, _, _, hrun⟩ | ⟨d, _, _, _, hrun⟩ | ⟨d, _, _, hrun⟩⟩
  · cases hb
  · rw [hrun] at hr
    obtain ⟨hc, sect, ls, ht, hl, hm⟩ := trailerRun_done h hr
    subst hc ht
    have hm : parseFieldsFold ls = some ts := hm
    obtain ⟨cb, hrc, h1, h2⟩ := framed_recv hfr hl (parseFieldsFold_sound ch h false ls ts hm)
    exact ⟨cb, _, hrc, h1, h2⟩
  · rw [hrun] at hr
    cases hr
  · rw [hrun] at hr
    cases hr

theorem chunkedRun_done_server (b : BodyLimits) (s c rest : Bytes) (ts : List Field)
    (hr : chunkedRun (some b) s = .done c ts rest) :
    (∃ cb tlen tlines, RecvChunked ch false s cb rest tlen ∧ cb.content = c ∧ cb.trailers = ts ∧
      tlen ≤ b.maxTrailer ∧ ChunkedTrailerLines ch s tlines ∧
      parseFieldsStrict tlines = some ts ∧ ∀ l ∈ tlines, l.length ≤ b.maxFieldLine) ∧
    ¬ ChunkedBroken ch false s ∧ ¬ TrailerFold ch s ∧
      (ch.obsFold = .reject → ¬ TrailerTooLarge b ch s) := by
  rcases run_cases h (some b) s with ⟨b', hb, parts, chunks, raw, size, exts, tail, _, _, _, _, _,
      _, h1, _⟩ | ⟨_, ⟨d, t, hfr, _, _, hrun⟩ | ⟨d, _, _, _, hrun⟩ | ⟨d, _, _, hrun⟩⟩
  · cases hb
    rw [chunkedRun_frame, h1] at hr
    cases hr
  · rw [hrun] at hr
    obtain ⟨hc, sect, ls, ht, hl, hm⟩ := trailerRun_done h hr
    subst hc ht
    obtain ⟨hfold, hbig, hstrict⟩ : hasFoldB ls = false ∧ tooLarge b sect = false ∧
      parseFieldsStrict ls = some ts := hm
    have hbig2 := hbig
    unfold tooLarge at hbig2
    rw [Bool.or_eq_false_iff] at hbig2
    have hnoFLTL : ¬ FieldLineTooLong ch b.maxFieldLine sect := by
      rw [← fieldLineTooLongB_iff ch h.lf h.cr, hbig2.2]
      exact Bool.false_ne_true
    have hlines : ∀ l ∈ ls, l.length ≤ b.maxFieldLine := by
      intro l hlm
      refine Nat.le_of_not_lt (fun hgt => hnoFLTL ?_)
      have hpl := ((parseFieldsStrict_lines ls ts).mp hstrict).1 l hlm
      have hcr : bCR ∉ l := by simpa using hpl.1
      have hlast : ¬ l.getLast? = some bCR := by
        intro e
        obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp e
        exact hcr (by simp)
      obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp hlm
      subst hsplit
      obtain ⟨before, after, he, hb⟩ := lines_split pre hl
      exact ⟨before, pre, l, after, l, he, hb, lines_mem_noLF hl l hlm,
        by rw [ite_eq_right hlast]; exact (normCR_strict h).mpr ⟨hcr, rfl⟩, Or.inl hpl.2,
        by rw [ite_eq_right hlast]; exact hgt⟩
    obtain ⟨cb, hrc, h1, h2⟩ := framed_recv hfr hl
      ((recvFieldSection_strict_iff ch h false ls ts).mpr hstrict)
    refine ⟨⟨cb, _, ls, hrc, h1, h2, Nat.le_of_not_lt (of_decide_eq_false hbig2.1),
      (ctl_framed h).mpr ⟨_, _, _, hfr, hl⟩, hstrict, hlines⟩, ?_, ?_, ?_⟩
    · exact fun hb => hb ⟨[], cb, rest, _, by simpa using hrc⟩
    · exact notFold h hfr (fun sect' ls' rest' he hl' => by
        obtain ⟨_, hls, _⟩ := complete_unique h hl hl' he
        subst hls
        exact hfold)
    · intro hfoldc htl
      obtain ⟨d', t', hf', hcase⟩ := tooLarge_inv h hfoldc htl
      obtain ⟨_, ht'⟩ := framed_unique h hfr hf'
      subst ht'
      rcases hcase with ⟨part, hp, hbg⟩ | ⟨sect', ls', rest', ts', he, hl', hs', hnot⟩
      · rw [(partOf_complete h hl rest part).mp hp, hbig] at hbg
        cases hbg
      · obtain ⟨_, hls, _⟩ := complete_unique h hl hl' he
        subst hls
        exact hnot hlines
  · rw [hrun] at hr
    cases hr
  · rw [hrun] at hr
    cases hr

theorem chunkedRun_more (lim : Option BodyLimits) (s c : Bytes)
    (hr : chunkedRun lim s = .more c) :
    (¬ ∃ cb rest tlen, RecvChunked ch true s cb rest tlen) ∧
    (∃ ext cb rest tlen, RecvChunked ch true (s ++ ext) cb rest tlen) ∧
    Interface.ChunkContentPrefix ch s c := by
  rcases run_cases h lim s with ⟨b, hb, parts, chunks, raw, size, exts, tail, _, _, _, _, _,
      _, h1, _⟩ | ⟨_, ⟨d, t, hfr, hpre, hF, hrun⟩ | ⟨d, hpre, ⟨ext, d', hfe⟩, hF, hrun⟩ |
      ⟨d, _, _, hrun⟩⟩
  · subst hb
    rw [chunkedRun_frame, h1] at hr
    cases hr
  · rw [hrun] at hr
    obtain ⟨hc, sect, ls, tail, ht0, hl, ht, hok, htl⟩ := trailerRun_more h hr
    subst hc ht0
    refine ⟨?_, ?_, hpre⟩
    · rintro ⟨cb, rest, tlen, hrc⟩
      obtain ⟨sect', tl, hf', hl', _, _⟩ := recv_framed h hrc
      obtain ⟨_, he⟩ := framed_unique h hfr hf'
      exact complete_not_unfinished h hl' hl ht he.symm
    · obtain ⟨ext, sect', ls', he, hl', hok'⟩ := trailer_extend hl hok htl
      have hs : (parseFieldsFold ls').isSome = true := by
        rw [parseFieldsFold_isSome]
        exact hok'
      obtain ⟨fs, hfs⟩ := Option.isSome_iff_exists.mp hs
      have hfe := framed_append hfr ext
      rw [he] at hfe
      obtain ⟨cb, hrc, _, _⟩ := framed_recv (rest := []) hfe hl'
        (parseFieldsFold_sound ch h false ls' fs hfs)
      exact ⟨ext, cb, [], _, hrc⟩
  · rw [hrun] at hr
    cases hr
    refine ⟨?_, ?_, hpre⟩
    · rintro ⟨cb, rest, tlen, hrc⟩
      obtain ⟨sect', tl, hf', _⟩ := recv_framed h hrc
      exact no_framed h hF (fun _ _ e => by cases e) ⟨_, _, hf'⟩
    · have hfe' : Framed ch (s ++ ext) d' ([] ++ bCR :: bLF :: []) := by simpa using hfe
      obtain ⟨cb, hrc, _, _⟩ := framed_recv hfe' Lines.nil (nil_section ch true)
      exact ⟨ext, cb, [], _, hrc⟩
  · rw [hrun] at hr
    cases hr

theorem chunkedRun_broken_client (s c : Bytes) (e : RequestError)
    (hr : chunkedRun none s = .broken c e) :
    e = .badChunked ∧ ChunkedBroken ch true s ∧ Interface.ChunkContentPrefix ch s c := by
  rcases run_cases h none s with ⟨b, hb, _⟩ |
    ⟨_, ⟨d, t, hfr, hpre, _, hrun⟩ | ⟨d, _, _, _, hrun⟩ | ⟨d, hpre, hF, hrun⟩⟩
  · cases hb
  · rw [hrun] at hr
    obtain ⟨hc, he, hng, _⟩ := trailerRun_broken_none h hr
    subst hc he
    exact ⟨rfl, broken_of_noGood h hfr hng, hpre⟩
  · rw [hrun] at hr
    cases hr
  · rw [hrun] at hr
    cases hr
    exact ⟨rfl, broken_of_fr h hF true, hpre⟩

theorem chunkedRun_broken_server (hfold : ch.obsFold = .reject) (b : BodyLimits) (s c : Bytes)
    (e : RequestError) (hr : chunkedRun (some b) s = .broken c e) :
    ∃ seen, seen <+: s ∧ chunkedRun (some b) seen = .broken c e ∧
    Interface.ChunkContentPrefix ch seen c ∧
    ((e = .obsFold ∧ TrailerFold ch seen) ∨
     (e = .trailerTooLarge ∧ TrailerTooLarge b ch seen ∧ ¬ TrailerFold ch seen) ∨
     (e = .badChunked ∧ ChunkedBroken ch false seen ∧ ¬ TrailerFold ch seen ∧
       ¬ TrailerTooLarge b ch seen) ∨
     (e = .contentTooLarge ∧ ContentOver ch false b.maxContent seen ∧
       ¬ ChunkedBroken ch false seen ∧ ¬ TrailerFold ch seen ∧ ¬ TrailerTooLarge b ch seen)) := by
  have hr0 := hr
  rcases run_cases h (some b) s with ⟨b', hb, parts, chunks, raw, size, exts, tail, hs, hp, hraw,
      hpr, hz, hlim, h1, h2⟩ | ⟨_, ⟨d, t, hfr, hpre, hF, hrun⟩ | ⟨d, _, _, _, hrun⟩ |
      ⟨d, hpre, hF, hrun⟩⟩
  · cases hb
    rw [chunkedRun_frame, h1] at hr
    have hr : ChunkRun.broken ([] ++ concat (chunks.map (·.data))) .contentTooLarge =
      .broken c e := hr
    injection hr with hc he
    subst hc he
    have hseen : fr none [] (concat parts ++ (raw ++ [bCR, bLF])) =
        .more ([] ++ concat (chunks.map (·.data))) := by
      rw [fr_skip h hp, fr_short none _ hraw hpr hz rfl (Nat.zero_le _)]
      simp
    have hnone := no_framed h hseen (fun _ _ e => by cases e)
    have hex : ∃ ext cb rest tlen,
        RecvChunked ch false (concat parts ++ (raw ++ [bCR, bLF]) ++ ext) cb rest tlen := by
      obtain ⟨ext, d, hfe⟩ := data_completes h (r := []) hraw hpr hz (Nat.zero_le _)
      have hfp := framed_parts hp hfe
      have hfp' : Framed ch (concat parts ++ (raw ++ [bCR, bLF]) ++ ext)
          (concat (chunks.map (·.data)) ++ d) ([] ++ bCR :: bLF :: []) := by
        simpa [List.append_assoc] using hfp
      obtain ⟨cb, hrc, _, _⟩ := framed_recv hfp' Lines.nil (nil_section ch false)
      exact ⟨ext, cb, [], _, hrc⟩
    refine ⟨concat parts ++ (raw ++ [bCR, bLF]), ⟨tail, by rw [hs]; simp⟩, ?_, ?_,
      Or.inr (Or.inr (Or.inr ⟨rfl, And.intro hex ?_, fun hb => hb hex, ?_, ?_⟩))⟩
    · rw [chunkedRun_frame, h2]
      rfl
    · have := ccp_parts hp (Interface.ChunkContentPrefix.empty (ch := ch) (raw ++ [bCR, bLF]))
      simpa using this
    · intro ext cb rest tlen hrc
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
    · intro hf
      obtain ⟨d, sect, ls, rest, hfr, _⟩ := trailerFold_inv h hf
      exact hnone ⟨d, _, hfr⟩
    · intro hx
      obtain ⟨d, t, hfr, _⟩ := tooLarge_inv h hfold hx
      exact hnone ⟨d, t, hfr⟩
  · rw [hrun] at hr
    obtain ⟨hc, hcase⟩ := trailerRun_broken_some h hr
    subst hc
    refine ⟨s, List.prefix_refl s, hr0, hpre, ?_⟩
    rcases hcase with ⟨he, sect, ls, rest, ht, hl, hf⟩ | ⟨he, hnofold, part, hp, hbig⟩ |
      ⟨he, hnofold, hng, hparts⟩
    · subst he ht
      exact Or.inl ⟨rfl, trailerFold_mk h hfr hl hf⟩
    · subst he
      exact Or.inr (Or.inl ⟨rfl, tooLarge_mk h hfr hp hbig, notFold h hfr hnofold⟩)
    · subst he
      refine Or.inr (Or.inr (Or.inl ⟨rfl, brokenS_of_noGood h hfr hng, notFold h hfr hnofold, ?_⟩))
      intro htl
      obtain ⟨d', t', hf', hc⟩ := tooLarge_inv h hfold htl
      obtain ⟨_, ht'⟩ := framed_unique h hfr hf'
      subst ht'
      rcases hc with ⟨part, hp, hbg⟩ | ⟨sect', ls', rest', ts', he, hl', hs', _⟩
      · rw [hparts part hp] at hbg
        cases hbg
      · have := hng [] sect' ls' rest' (by rw [he]; simp) hl'
        rw [hs'] at this
        cases this
  · rw [hrun] at hr
    cases hr
  · rw [hrun] at hr
    cases hr
    have hnone := no_framed h hF (fun _ _ e => by cases e)
    refine ⟨s, List.prefix_refl s, hr0, hpre,
      Or.inr (Or.inr (Or.inl ⟨rfl, broken_of_fr h hF false, ?_, ?_⟩))⟩
    · intro hf
      obtain ⟨d, sect, ls, rest, hfr, _⟩ := trailerFold_inv h hf
      exact hnone ⟨d, _, hfr⟩
    · intro hx
      obtain ⟨d, t, hfr, _⟩ := tooLarge_inv h hfold hx
      exact hnone ⟨d, t, hfr⟩

end

/-! ## More octets -/

theorem run_trailer_append {lim : Option BodyLimits} {s d t : Bytes}
    (hF : fr lim [] s = .trailer d t) (x : Bytes) :
    chunkedRun lim (s ++ x) = trailerRun lim d (t ++ x) := by
  have g := fr_append lim x s.length s [] (Nat.le_refl _)
  rw [hF] at g
  have g : fr lim [] (s ++ x) = Frame.trailer d (t ++ x) := g
  rw [chunkedRun_frame, g]
  rfl

theorem chunkedRun_broken_append (s c more : Bytes) (e : RequestError)
    (hr : chunkedRun none s = .broken c e) : chunkedRun none (s ++ more) = .broken c e := by
  have h := strict_ok
  rcases run_cases h none s with ⟨b, hb, _⟩ |
    ⟨_, ⟨d, t, _, _, hF, hrun⟩ | ⟨d, _, _, _, hrun⟩ | ⟨d, _, hF, hrun⟩⟩
  · cases hb
  · rw [hrun] at hr
    obtain ⟨hc, he, _, happ⟩ := trailerRun_broken_none h hr
    subst hc he
    rw [run_trailer_append hF]
    exact happ more
  · rw [hrun] at hr
    cases hr
  · rw [hrun] at hr
    cases hr
    have g := fr_append none more s.length s [] (Nat.le_refl _)
    rw [hF] at g
    have g : fr none [] (s ++ more) = Frame.broken c .badChunked := g
    rw [chunkedRun_frame, g]
    rfl

theorem chunkedRun_done_append (lim : Option BodyLimits) (s c rest more : Bytes)
    (ts : List Field) (hr : chunkedRun lim s = .done c ts rest) :
    chunkedRun lim (s ++ more) = .done c ts (rest ++ more) := by
  have h := strict_ok
  rcases run_cases h lim s with ⟨b, hb, parts, chunks, raw, size, exts, tail, _, _, _, _, _,
      _, h1, _⟩ | ⟨heq, ⟨d, t, _, _, hF, hrun⟩ | ⟨d, _, _, _, hrun⟩ | ⟨d, _, _, hrun⟩⟩
  · subst hb
    rw [chunkedRun_frame, h1] at hr
    cases hr
  · rw [hrun] at hr
    rw [run_trailer_append (heq.trans hF)]
    exact trailerRun_done_append h hr more
  · rw [hrun] at hr
    cases hr
  · rw [hrun] at hr
    cases hr

theorem fin_content (lim : Option BodyLimits) (F : Frame) : (F.fin lim).content = F.content := by
  cases F with
  | trailer c t => exact trailerRun_content lim c t
  | more c => rfl
  | broken c e => rfl

theorem chunkedRun_more_append (lim : Option BodyLimits) (s c more : Bytes)
    (hr : chunkedRun lim s = .more c) : c <+: (chunkedRun lim (s ++ more)).content := by
  rw [chunkedRun_frame] at hr
  rw [chunkedRun_frame, fin_content]
  have g := fr_append lim more s.length s [] (Nat.le_refl _)
  cases hF : fr lim [] s with
  | trailer c' t =>
    rw [hF] at g hr
    have g : fr lim [] (s ++ more) = Frame.trailer c' (t ++ more) := g
    have hc := trailerRun_content lim c' t
    have hr : trailerRun lim c' t = .more c := hr
    rw [hr] at hc
    have hc : c = c' := hc
    rw [g, hc]
    exact List.prefix_refl _
  | more c' =>
    rw [hF] at g hr
    have hr : ChunkRun.more c' = .more c := hr
    cases hr
    exact g
  | broken c' e =>
    rw [hF] at hr
    cases hr

end Http1Spec.Ref.ChunkedFacts
