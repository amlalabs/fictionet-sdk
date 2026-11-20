import Http1Reference.ChunkedFacts6

/-!
# What each answer of `chunkedRun` means (RFC 9112 7.1, 7.1.2)

The proofs of the theorems stated in `Chunked.lean`.
-/

namespace Http1Spec.Ref.ChunkedFacts

set_option autoImplicit false

section
variable {ch : Choices} (h : StrictLines ch)
include h

theorem recvChunked_unique {f f' : Bool} {s rest rest' : Bytes} {cb cb' : ChunkedBody}
    {tlen tlen' : Nat} (h1 : RecvChunked ch f s cb rest tlen)
    (h2 : RecvChunked ch f' s cb' rest' tlen') :
    cb.content = cb'.content ∧ rest = rest' ∧ tlen = tlen' := by
  obtain ⟨sect, tl, hf, hl, _, hlen⟩ := recv_framed h h1
  obtain ⟨sect', tl', hf', hl', _, hlen'⟩ := recv_framed h h2
  obtain ⟨hd, ht⟩ := framed_unique h hf hf'
  obtain ⟨hs, _, hr⟩ := complete_unique h hl hl' ht
  exact ⟨hd, hr, by rw [← hlen, ← hlen', hs]⟩

theorem chunkedRun_done_client (b : BodyLimits) (s c rest : Bytes) (ts : List Field)
    (hr : chunkedRun false b s = .done c ts rest) :
    ∃ cb tlen, RecvChunked ch true s cb rest tlen ∧ cb.content = c ∧ cb.trailers = ts := by
  rcases run_cases h false b s with ht |
    ⟨_, ⟨d, t, hfr, _, _, hrun⟩ | ⟨d, _, _, _, hrun⟩ | ⟨d, _, _, hrun⟩⟩
  · obtain ⟨seen, C, _, h1, _⟩ := trip_facts h ht
    rw [chunkedRun_frame, h1] at hr
    cases hr
  · rw [hrun] at hr
    obtain ⟨hc, sect, ls, ht, hl, _, hm⟩ := trailerRun_done h hr
    subst hc ht
    have hm : parseFieldsFold ls = some ts := hm
    obtain ⟨cb, hrc, h1, h2⟩ := framed_recv hfr hl (parseFieldsFold_sound ch h false ls ts hm)
    exact ⟨cb, _, hrc, h1, h2⟩
  · rw [hrun] at hr
    cases hr
  · rw [hrun] at hr
    cases hr

theorem chunkedRun_done_server (b : BodyLimits) (s c rest : Bytes) (ts : List Field)
    (hr : chunkedRun true b s = .done c ts rest) :
    (∃ cb tlen tlines, RecvChunked ch false s cb rest tlen ∧ cb.content = c ∧ cb.trailers = ts ∧
      tlen ≤ b.maxTrailer ∧ ChunkedTrailerLines ch s tlines ∧
      parseFieldsStrict tlines = some ts ∧ ∀ l ∈ tlines, l.length ≤ b.maxFieldLine) ∧
    ¬ ChunkedBroken ch false s ∧ ¬ TrailerFold ch s ∧
      (ch.obsFold = .reject → ¬ TrailerTooLarge b ch s) := by
  rcases run_cases h true b s with ht |
    ⟨_, ⟨d, t, hfr, _, _, hrun⟩ | ⟨d, _, _, _, hrun⟩ | ⟨d, _, _, hrun⟩⟩
  · obtain ⟨seen, C, _, h1, _⟩ := trip_facts h ht
    rw [chunkedRun_frame, h1] at hr
    cases hr
  · rw [hrun] at hr
    obtain ⟨hc, sect, ls, ht, hl, hbig, hm⟩ := trailerRun_done h hr
    subst hc ht
    obtain ⟨hfold, hstrict⟩ : hasFoldB ls = false ∧ parseFieldsStrict ls = some ts := hm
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

theorem chunkedRun_more (server : Bool) (b : BodyLimits) (s c : Bytes)
    (hr : chunkedRun server b s = .more c) :
    (¬ ∃ cb rest tlen, RecvChunked ch true s cb rest tlen) ∧
    (∃ ext cb rest tlen, RecvChunked ch true (s ++ ext) cb rest tlen) ∧
    Interface.ChunkContentPrefix ch s c := by
  rcases run_cases h server b s with ht |
    ⟨_, ⟨d, t, hfr, hpre, hF, hrun⟩ | ⟨d, hpre, ⟨ext, d', hfe⟩, hF, hrun⟩ | ⟨d, _, _, hrun⟩⟩
  · obtain ⟨seen, C, _, h1, _⟩ := trip_facts h ht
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
      exact recv_of_good h hfr ⟨ext, sect', ls', [], he, hl', hok'⟩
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

theorem chunkedRun_broken_client (b : BodyLimits) (s c : Bytes) (e : RequestError)
    (hr : chunkedRun false b s = .broken c e) :
    Interface.ChunkContentPrefix ch s c ∧
    ((e = .badChunked ∧ ChunkedBroken ch true s) ∨
     (e = .trailerTooLarge ∧ ¬ ChunkedBroken ch true s) ∨
     (e = .contentTooLarge ∧ ∃ seen, seen <+: s ∧
       chunkedRun false b seen = .broken c .contentTooLarge ∧ ¬ ChunkedBroken ch true seen)) := by
  rcases run_cases h false b s with ht |
    ⟨_, ⟨d, t, hfr, hpre, _, hrun⟩ | ⟨d, _, _, _, hrun⟩ | ⟨d, hpre, hF, hrun⟩⟩
  · obtain ⟨seen, C, hseen, h1, h2, _, hccp, _, hex, _⟩ := trip_facts h ht
    rw [chunkedRun_frame, h1] at hr
    have hr : ChunkRun.broken C .contentTooLarge = .broken c e := hr
    injection hr with hc he
    subst hc he
    refine ⟨hccp, Or.inr (Or.inr ⟨rfl, seen, hseen, ?_, fun hb => hb (hex true)⟩)⟩
    rw [chunkedRun_frame, h2]
    rfl
  · rw [hrun] at hr
    obtain ⟨hc, hcase⟩ := trailerRun_broken_client h hr
    subst hc
    rcases hcase with ⟨he, hng, _⟩ | ⟨he, hg⟩
    · exact ⟨hpre, Or.inl ⟨he, broken_of_noGood h hfr hng⟩⟩
    · exact ⟨hpre, Or.inr (Or.inl ⟨he, fun hb => hb (recv_of_good h hfr hg)⟩)⟩
  · rw [hrun] at hr
    cases hr
  · rw [hrun] at hr
    cases hr
    exact ⟨hpre, Or.inl ⟨rfl, broken_of_fr h hF true⟩⟩

theorem chunkedRun_broken_server (hfold : ch.obsFold = .reject) (b : BodyLimits) (s c : Bytes)
    (e : RequestError) (hr : chunkedRun true b s = .broken c e) :
    ∃ seen, seen <+: s ∧ chunkedRun true b seen = .broken c e ∧
    Interface.ChunkContentPrefix ch seen c ∧
    ((e = .obsFold ∧ TrailerFold ch seen) ∨
     (e = .trailerTooLarge ∧ TrailerTooLarge b ch seen ∧ ¬ TrailerFold ch seen) ∨
     (e = .badChunked ∧ ChunkedBroken ch false seen ∧ ¬ TrailerFold ch seen ∧
       ¬ TrailerTooLarge b ch seen) ∨
     (e = .contentTooLarge ∧ ContentOver ch false b.maxContent seen ∧
       ¬ ChunkedBroken ch false seen ∧ ¬ TrailerFold ch seen ∧ ¬ TrailerTooLarge b ch seen)) := by
  have hr0 := hr
  rcases run_cases h true b s with ht |
    ⟨_, ⟨d, t, hfr, hpre, hF, hrun⟩ | ⟨d, _, _, _, hrun⟩ | ⟨d, hpre, hF, hrun⟩⟩
  · obtain ⟨seen, C, hseen, h1, h2, hccp, _, hnone, hex, hall⟩ := trip_facts h ht
    rw [chunkedRun_frame, h1] at hr
    have hr : ChunkRun.broken C .contentTooLarge = .broken c e := hr
    injection hr with hc he
    subst hc he
    refine ⟨seen, hseen, ?_, hccp,
      Or.inr (Or.inr (Or.inr ⟨rfl, And.intro (hex false) (hall false),
        fun hb => hb (hex false), ?_, ?_⟩))⟩
    · rw [chunkedRun_frame, h2]
      rfl
    · intro hf
      obtain ⟨d, sect, ls, rest, hfr, _⟩ := trailerFold_inv h hf
      exact hnone ⟨d, _, hfr⟩
    · intro hx
      obtain ⟨d, t, hfr, _⟩ := tooLarge_inv h hfold hx
      exact hnone ⟨d, t, hfr⟩
  · rw [hrun] at hr
    obtain ⟨hc, hcase⟩ := trailerRun_broken_server h hr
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

theorem run_trailer_append {server : Bool} {b : BodyLimits} {s d t : Bytes}
    (hF : fr (some b) [] s = .trailer d t) (x : Bytes) :
    chunkedRun server b (s ++ x) = trailerRun server b d (t ++ x) := by
  have g := fr_append (some b) x s.length s [] (Nat.le_refl _)
  rw [hF] at g
  have g : fr (some b) [] (s ++ x) = Frame.trailer d (t ++ x) := g
  rw [chunkedRun_frame, g]
  rfl

theorem chunkedRun_broken_append (b : BodyLimits) (s c more : Bytes)
    (hr : chunkedRun false b s = .broken c .badChunked) :
    chunkedRun false b (s ++ more) = .broken c .badChunked := by
  have h := strict_ok
  rcases run_cases h false b s with ht |
    ⟨heq, ⟨d, t, _, _, hF, hrun⟩ | ⟨d, _, _, _, hrun⟩ | ⟨d, _, hF, hrun⟩⟩
  · obtain ⟨seen, C, _, h1, _⟩ := trip_facts h ht
    rw [chunkedRun_frame, h1] at hr
    have hr : ChunkRun.broken C .contentTooLarge = .broken c .badChunked := hr
    injection hr with _ he
    cases he
  · rw [hrun] at hr
    obtain ⟨hc, hcase⟩ := trailerRun_broken_client h hr
    subst hc
    rcases hcase with ⟨_, _, happ⟩ | ⟨he, _⟩
    · rw [run_trailer_append (heq.trans hF)]
      exact happ more
    · cases he
  · rw [hrun] at hr
    cases hr
  · rw [hrun] at hr
    cases hr
    have g := fr_append (some b) more s.length s [] (Nat.le_refl _)
    rw [heq.trans hF] at g
    have g : fr (some b) [] (s ++ more) = Frame.broken c .badChunked := g
    rw [chunkedRun_frame, g]
    rfl

theorem chunkedRun_done_append (server : Bool) (b : BodyLimits) (s c rest more : Bytes)
    (ts : List Field) (hr : chunkedRun server b s = .done c ts rest) :
    chunkedRun server b (s ++ more) = .done c ts (rest ++ more) := by
  have h := strict_ok
  rcases run_cases h server b s with ht |
    ⟨heq, ⟨d, t, _, _, hF, hrun⟩ | ⟨d, _, _, _, hrun⟩ | ⟨d, _, _, hrun⟩⟩
  · obtain ⟨seen, C, _, h1, _⟩ := trip_facts h ht
    rw [chunkedRun_frame, h1] at hr
    cases hr
  · rw [hrun] at hr
    rw [run_trailer_append (heq.trans hF)]
    exact trailerRun_done_append h hr more
  · rw [hrun] at hr
    cases hr
  · rw [hrun] at hr
    cases hr

theorem fin_content (server : Bool) (b : BodyLimits) (F : Frame) :
    (F.fin server b).content = F.content := by
  cases F with
  | trailer c t => exact trailerRun_content server b c t
  | more c => rfl
  | broken c e => rfl

theorem chunkedRun_more_append (server : Bool) (b : BodyLimits) (s c more : Bytes)
    (hr : chunkedRun server b s = .more c) :
    c <+: (chunkedRun server b (s ++ more)).content := by
  rw [chunkedRun_frame] at hr
  rw [chunkedRun_frame, fin_content]
  have g := fr_append (some b) more s.length s [] (Nat.le_refl _)
  cases hF : fr (some b) [] s with
  | trailer c' t =>
    rw [hF] at g hr
    have g : fr (some b) [] (s ++ more) = Frame.trailer c' (t ++ more) := g
    have hc := trailerRun_content server b c' t
    have hr : trailerRun server b c' t = .more c := hr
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
