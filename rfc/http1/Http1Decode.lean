import Http1Reference
import Http1Properties.OneMeaning

/-!
# A message read from a whole octet stream (RFC 9112 2.1, 6, 7.1)

The readers of `Http1Reference` decide one rule each. This file puts them
together into what a recipient reads from the octets of a connection: the
head (`headOf`, `decodeHead`, `framingF`), then the body by its framing
(`bodyRun`: the first `n` octets for Content-Length, `chunkedRun` for
chunked, every octet until the close otherwise).

* `chunkedRun_done_iff`: the chunked reader ends a body exactly when the
  spec's `RecvChunked` reads one there, within the recipient's limits.
-/

namespace Http1Spec.Ref

set_option autoImplicit false

namespace ChunkedFacts

open HeadFacts

section
variable {ch : Choices} (h : StrictLines ch)
include h

/-- The chunks the reader goes through, under a content limit that none of
them passes. -/
theorem fr_skip_lim {b : BodyLimits} {parts : List Bytes} {chunks : List Chunk}
    (hp : Each2 (RecvChunk ch) parts chunks) : ∀ (c x : Bytes),
    (c ++ concat (chunks.map (·.data))).length ≤ b.maxContent →
    fr (some b) c (concat parts ++ x) = fr (some b) (c ++ concat (chunks.map (·.data))) x := by
  induction hp with
  | nil => intro c x _; simp [concat]
  | @cons part ck parts chunks hc _ ih =>
    intro c x hlen
    obtain ⟨l, hl, hpl, hne, rfl⟩ := recvChunk_inv h hc
    have e : concat ((l ++ bCR :: bLF :: (ck.data ++ [bCR, bLF])) :: parts) ++ x =
        l ++ bCR :: bLF :: (ck.data ++ bCR :: bLF :: (concat parts ++ x)) := by simp [concat]
    have hz : ck.data.length ≠ 0 := by
      intro e0
      exact hne (List.eq_nil_of_length_eq_zero e0)
    have hlen' : (c ++ ck.data ++ concat (chunks.map (·.data))).length ≤ b.maxContent := by
      simpa [concat] using hlen
    have ho : over (some b) c.length ck.data.length = false := by
      simp only [over, decide_eq_false_iff_not, Nat.not_lt]
      simp only [List.length_append] at hlen'
      omega
    rw [e, fr_chunk (some b) c hl hpl hz ho rfl, ih (c ++ ck.data) x hlen']
    simp [concat]

/-- What the reader finds at the last-chunk line is a run of chunks and the
last-chunk line, in the spec's terms; under a content limit, the content
after the first chunk is within it. -/
theorem fr_trailer (lim : Option BodyLimits) : ∀ (n : Nat) (s c d t : Bytes), s.length ≤ n →
    fr lim c s = .trailer d t →
    ∃ d', d = c ++ d' ∧ Framed ch s d' t ∧
      ∀ b, lim = some b → d' ≠ [] → d.length ≤ b.maxContent
  | n, s, c, d, t, hn, hF => by
    obtain ⟨l, hl, hs⟩ := size_cases s
    rcases hs with rfl | rfl | ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨y, r, hy, rfl⟩
    · rw [fr_unf lim c hl] at hF
      split at hF <;> cases hF
    · rw [fr_unfcr lim c hl] at hF
      split at hF <;> cases hF
    · cases hp : parseChunkLine l with
      | none =>
        rw [fr_none lim c hl hp r] at hF
        cases hF
      | some p =>
        obtain ⟨size, e⟩ := p
        by_cases hz : size = 0
        · subst hz
          rw [fr_last lim c hl hp r] at hF
          cases hF
          exact ⟨[], by simp, framed_last h hl hp _, fun _ _ hne => absurd rfl hne⟩
        · cases ho : over lim c.length size with
          | true =>
            rw [fr_over lim c hl hp hz ho r] at hF
            cases hF
          | false =>
            rcases data_cases r size with hr | ⟨dd, x, rfl, hd⟩ | ⟨dd, x, y', r', rfl, hd⟩
            · rw [fr_short lim c hl hp hz ho hr] at hF
              cases hF
            · rw [fr_cr lim c hl hp hz ho hd x] at hF
              split at hF <;> cases hF
            · by_cases hxy : (x == bCR && y' == bLF) = true
              · obtain ⟨rfl, rfl⟩ : x = bCR ∧ y' = bLF := by simpa using hxy
                have hne : dd ≠ [] := by
                  intro e0; rw [e0] at hd; exact hz hd.symm
                have hc := recvChunk_mk h hl (d := dd) (e := e) (by rw [hd]; exact hp) hne
                rw [fr_chunk lim c hl hp hz ho hd r'] at hF
                cases n with
                | zero => simp at hn
                | succ n =>
                  have hr' : r'.length ≤ n := by
                    simp only [List.length_append, List.length_cons] at hn
                    omega
                  obtain ⟨d'', rfl, hfr, hlim⟩ := fr_trailer lim n r' (c ++ dd) d t hr' hF
                  refine ⟨dd ++ d'', by simp, ?_, ?_⟩
                  · have e2 : l ++ bCR :: bLF :: (dd ++ bCR :: bLF :: r') =
                        (l ++ bCR :: bLF :: (dd ++ [bCR, bLF])) ++ r' := by simp
                    rw [e2]
                    exact framed_cons hc hfr
                  · intro b hb _
                    by_cases hd'' : d'' = []
                    · subst hd'' hb
                      have : ¬ (c.length + size > b.maxContent) := by
                        simpa [over] using ho
                      simp only [List.append_nil, List.length_append]
                      omega
                    · exact hlim b hb hd''
              · have hxy : (x == bCR && y' == bLF) = false := by simpa using hxy
                rw [fr_bad_end lim c hl hp hz ho hd hxy r'] at hF
                cases hF
    · rw [fr_bad_lf lim c hl r] at hF
      cases hF
    · rw [fr_bad_cr lim c hl hy r] at hF
      cases hF


/-- A field line of a section longer than the limit makes the section's octets
hold a field line too long (`FieldLineTooLong`). -/
theorem tooLong_of_line {ls : List Bytes} (hg : GoodLines ls)
    (hcr : ∀ l ∈ ls, bCR ∉ l ∧ startsWs l = false) (max : Nat) {l : Bytes} (hl : l ∈ ls)
    (hbig : l.length > max) (rest : Bytes) : FieldLineTooLong ch max (joinLines ls ++ rest) := by
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hl
  have hgp : GoodLines pre := (goodLines_append.mp hg).1
  have hl' := (goodLines_append.mp hg).2 l (List.mem_cons_self ..)
  obtain ⟨hlcr, hlws⟩ := hcr l hl
  have hlast : l.getLast? ≠ some bCR := by
    intro e
    exact hlcr (List.mem_of_getLast? e)
  refine ⟨joinLines pre, pre, l, bCR :: bLF :: (joinLines post ++ rest), l,
    by simp [joinLines_append, joinLines_cons], lines_joinLines ch pre hgp, hl'.2, ?_, Or.inl ?_, ?_⟩
  · rw [ite_eq_right_iff.mpr (fun e => absurd e hlast)]
    exact (normCR_strict h).mpr ⟨hlcr, rfl⟩
  · exact hlws
  · rw [ite_eq_right_iff.mpr (fun e => absurd e hlast)]
    simpa using hbig

/-- A section whose octets hold no field line over the limit has every line
within it. -/
theorem lines_within_of {sect : Bytes} {ls : List Bytes} (hl : Lines ch sect ls)
    (hcr : ∀ l ∈ ls, bCR ∉ l ∧ startsWs l = false) (max : Nat)
    (hno : fieldLineTooLongB max sect = false) : ∀ l ∈ ls, l.length ≤ max := by
  obtain ⟨rfl, hg⟩ := lines_strict h.lf hl
  intro l hm
  apply Classical.byContradiction
  intro hbig
  have := tooLong_of_line h hg hcr max hm (by omega) []
  rw [List.append_nil, ← fieldLineTooLongB_iff ch h.lf h.cr] at this
  rw [this] at hno
  cases hno

omit h in
theorem strict_lines {ls : List Bytes} {ts : List Field} (hp : parseFieldsStrict ls = some ts) :
    ∀ l ∈ ls, bCR ∉ l ∧ startsWs l = false := by
  intro l hm
  obtain ⟨h1, h2⟩ := ((parseFieldsStrict_lines ls ts).mp hp).1 l hm
  exact ⟨by simpa using h1, h2⟩


omit h in
theorem tooLongGo_nil (max fuel : Nat) (seen : Bool) : fieldLineTooLongGo max fuel seen [] = false := by
  cases fuel with
  | zero => rfl
  | succ f =>
    rw [tooLongGo_succ]
    simp [readLine]

omit h in
theorem tooLongGo_end (max fuel : Nat) (seen : Bool) (r : Bytes) :
    fieldLineTooLongGo max fuel seen (bCR :: bLF :: r) = false := by
  cases fuel with
  | zero => rfl
  | succ f =>
    rw [tooLongGo_succ]
    have : readLine (bCR :: bLF :: r) = .line [] r := readLine_crlf (l := []) r (by simp)
    simp [this]

omit h in
/-- Whole field lines within the limit, then octets with no field line too long,
hold no field line too long. -/
theorem tooLongGo_lines (max : Nat) {X : Bytes}
    (hX : ∀ fuel seen, fieldLineTooLongGo max fuel seen X = false) :
    ∀ (ls : List Bytes) (fuel : Nat) (seen : Bool),
    GoodLines ls → (∀ l ∈ ls, bCR ∉ l) → (∀ l ∈ ls, l.length ≤ max) →
    fieldLineTooLongGo max fuel seen (joinLines ls ++ X) = false
  | [], fuel, seen, _, _, _ => by rw [joinLines_nil, List.nil_append]; exact hX fuel seen
  | l :: ls, fuel, seen, hg, hcr, hle => by
    obtain ⟨⟨hne, hl⟩, hg'⟩ := goodLines_cons.mp hg
    have hlc : bCR ∉ l := hcr l (List.mem_cons_self ..)
    cases fuel with
    | zero => rfl
    | succ f =>
      have e : joinLines (l :: ls) ++ X = l ++ bCR :: bLF :: (joinLines ls ++ X) := by
        simp [joinLines_cons]
      rw [tooLongGo_succ, e, takeWhile_clean_append l _ hl hlc, readLine_crlf _ hl]
      have hlen : ¬ (l ++ List.takeWhile (fun x => x != bCR && x != bLF)
          (bCR :: bLF :: (joinLines ls ++ X))).length > max := by
        have : List.takeWhile (fun x : Byte => x != bCR && x != bLF)
            (bCR :: bLF :: (joinLines ls ++ X)) = [] := by simp
        rw [this, List.append_nil]
        exact Nat.not_lt.mpr (hle l (List.mem_cons_self ..))
      simp only [hlen, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have hne' : l.isEmpty = false := by
        cases l with
        | nil => exact absurd rfl hne
        | cons _ _ => rfl
      rw [hne']
      exact tooLongGo_lines max hX ls f _ hg' (fun x hx => hcr x (List.mem_cons_of_mem _ hx))
        (fun x hx => hle x (List.mem_cons_of_mem _ hx))

omit h in
theorem hasFoldGo_plain : ∀ (ls : List Bytes) (prev : Bool), (∀ l ∈ ls, startsWs l = false) →
    hasFoldGo prev ls = false
  | [], _, _ => rfl
  | l :: ls, prev, hw => by
    have := hw l (List.mem_cons_self ..)
    simp only [hasFoldGo, this, Bool.and_false, Bool.false_or]
    exact hasFoldGo_plain ls _ (fun x hx => hw x (List.mem_cons_of_mem _ hx))

/-- Chunks in the spec's terms are what the reader finds, under a content limit
the content is within. -/
theorem framed_fr_lim {s d t : Bytes} (hf : Framed ch s d t) (b : BodyLimits)
    (hlen : d.length ≤ b.maxContent) : fr (some b) [] s = .trailer d t := by
  obtain ⟨parts, chunks, lastRaw, lastLine, exts, he, hp, hlf, hn, hl, hd⟩ := hf
  obtain ⟨hcr, rfl⟩ := (normCR_strict h).mp hn
  have e : concat parts ++ lastLine ++ CRLF ++ t =
      concat parts ++ (lastLine ++ bCR :: bLF :: t) := by simp [CRLF]
  rw [he, e, fr_skip_lim h hp [] _ (by simpa [← hd] using hlen)]
  have := fr_last (some b) ([] ++ concat (chunks.map (·.data)))
    (clean_iff.mpr ⟨hcr, hlf⟩)
    ((parseChunkLine_iff _ _ _).mpr ((lastChunkLine_iff _ _).mp hl)) t
  rw [this, hd]
  simp

/-- A server's chunked reader ends the body at the front of `s` exactly when the
spec's `RecvChunked` reads one there (no obs-fold in its trailer section), with
its content within the server's content limit, its trailer section within the
trailer limit and each trailer line within the field-line limit (RFC 9112 7.1,
7.1.2; RFC 9110 5.4, 15.5.14). -/
theorem chunkedRun_server_done_iff (b : BodyLimits)
    (s c rest : Bytes) (ts : List Field) :
    chunkedRun true b s = .done c ts rest ↔
      ∃ cb tlen, RecvChunked ch false s cb rest tlen ∧ cb.content = c ∧ cb.trailers = ts ∧
        c.length ≤ b.maxContent ∧ tlen ≤ b.maxTrailer ∧
        ∀ tlines, ChunkedTrailerLines ch s tlines → ∀ l ∈ tlines, l.length ≤ b.maxFieldLine := by
  rw [chunkedRun_frame]
  constructor
  · intro hr
    cases hF : fr (some b) [] s with
    | more d => rw [hF] at hr; cases hr
    | broken d e => rw [hF] at hr; cases hr
    | trailer d t =>
      rw [hF] at hr
      obtain ⟨rfl, sect, ls, rfl, hl, hbig, hfold, hp⟩ := trailerRun_done h hr
      obtain ⟨d', hd, hfr, hlim⟩ := fr_trailer h (some b) _ s [] _ _ (Nat.le_refl _) hF
      simp only [List.nil_append] at hd
      obtain ⟨cb, hrc, hc, htc⟩ :=
        framed_recv hfr hl ((recvFieldSection_strict_iff ch h false ls ts).mpr hp)
      have hbig' := hbig
      unfold tooLarge at hbig'
      rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt] at hbig'
      refine ⟨cb, _, hrc, hc.trans hd.symm, htc, ?_, hbig'.1, ?_⟩
      · by_cases hz : d' = []
        · rw [hd, hz]; exact Nat.zero_le _
        · exact hlim b rfl hz
      · intro tl htl
        obtain ⟨d2, sect2, rest2, hfr2, hl2⟩ := (ctl_framed h).mp htl
        obtain ⟨_, ht⟩ := framed_unique h hfr hfr2
        obtain ⟨rfl, rfl, _⟩ := complete_unique h hl hl2 ht
        exact lines_within_of h hl (strict_lines hp) _ hbig'.2
  · rintro ⟨cb, tlen, hrc, rfl, rfl, hcl, htl, hlines⟩
    obtain ⟨sect, tl, hfr, hl, hfs, hlen⟩ := recv_framed h hrc
    rw [framed_fr_lim h hfr b hcl]
    show trailerRun true b cb.content (sect ++ bCR :: bLF :: rest) = _
    have hp := (recvFieldSection_strict_iff ch h false tl cb.trailers).mp hfs
    have hcrws := strict_lines hp
    have hle : ∀ l ∈ tl, l.length ≤ b.maxFieldLine :=
      hlines tl ((ctl_framed h).mpr ⟨_, sect, rest, hfr, hl⟩)
    obtain ⟨hsect, hg⟩ := lines_strict h.lf hl
    have hfold : hasFoldB tl = false := by
      unfold hasFoldB
      rw [hasFoldGo_plain tl false (fun l hm => (hcrws l hm).2), Bool.and_false]
    have hbig : tooLarge b sect = false := by
      unfold tooLarge fieldLineTooLongB
      rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt]
      refine ⟨by rw [hlen]; exact htl, ?_⟩
      rw [hsect, ← List.append_nil (joinLines tl)]
      exact tooLongGo_lines _ (tooLongGo_nil _) tl _ false hg (fun l hm => (hcrws l hm).1) hle
    rw [tr_complete_server h hl, hfold, hbig, hp]
    rfl

/-- A client's chunked reader ends the body at the front of `s` only where the
spec's `RecvChunked` reads one, each obs-fold of the trailer section replaced
by one SP (RFC 9112 5.2, 7.1, 7.1.2). -/
theorem chunkedRun_client_done {b : BodyLimits} {s c rest : Bytes} {ts : List Field}
    (hr : chunkedRun false b s = .done c ts rest) :
    ∃ cb tlen, RecvChunked ch true s cb rest tlen ∧ cb.content = c ∧ cb.trailers = ts := by
  rw [chunkedRun_frame] at hr
  cases hF : fr (some b) [] s with
  | more d => rw [hF] at hr; cases hr
  | broken d e => rw [hF] at hr; cases hr
  | trailer d t =>
    rw [hF] at hr
    obtain ⟨rfl, sect, ls, rfl, hl, _, hp⟩ := trailerRun_done h hr
    obtain ⟨d', hd, hfr, _⟩ := fr_trailer h (some b) _ s [] _ _ (Nat.le_refl _) hF
    simp only [List.nil_append] at hd
    obtain ⟨cb, hrc, hc, htc⟩ := framed_recv hfr hl (parseFieldsFold_sound ch h false ls ts hp)
    exact ⟨cb, _, hrc, hc.trans hd.symm, htc⟩

/-- A body the client's chunked reader ends is within the client's limits: its
content within what it can count, and no part of its trailer section over the
trailer limit or with a field line over the field-line limit (RFC 9110 5.4). -/
theorem chunkedRun_client_within {b : BodyLimits} {s c rest : Bytes} {ts : List Field}
    (hr : chunkedRun false b s = .done c ts rest) :
    c.length ≤ b.maxContent ∧ ¬ ∃ part, ChunkedTrailerPart ch s part ∧
      (part.length > b.maxTrailer ∨ FieldLineTooLong ch b.maxFieldLine part) := by
  rw [chunkedRun_frame] at hr
  cases hF : fr (some b) [] s with
  | more d => rw [hF] at hr; cases hr
  | broken d e => rw [hF] at hr; cases hr
  | trailer d t =>
    rw [hF] at hr
    obtain ⟨rfl, sect, ls, rfl, hl, hbig, -⟩ := trailerRun_done h hr
    obtain ⟨d', hd, hfr, hlim⟩ := fr_trailer h (some b) _ s [] _ _ (Nat.le_refl _) hF
    simp only [List.nil_append] at hd
    refine ⟨?_, ?_⟩
    · by_cases hz : d' = []
      · rw [hd, hz]; exact Nat.zero_le _
      · exact hlim b rfl hz
    · rintro ⟨part, hpart, hbad⟩
      obtain ⟨d2, t2, hfr2, hpo⟩ := ctp_framed.mp hpart
      obtain ⟨-, rfl⟩ := framed_unique h hfr hfr2
      have hp := (partOf_complete h hl rest part).mp hpo
      subst hp
      rw [(tooLarge_iff h b part).mpr hbad] at hbig
      cases hbig
/-- Where the spec's `RecvChunked` reads a chunked body with obs-fold replaced,
its content within what the client can count and its trailer section within
the client's limits, the client's reader ends the body there, with the same
content (RFC 9112 7.1, 7.1.2). -/
theorem chunkedRun_client_of_recv {b : BodyLimits} {s rest : Bytes} {cb : ChunkedBody}
    {tlen : Nat} (hrc : RecvChunked ch true s cb rest tlen) (hcl : cb.content.length ≤ b.maxContent)
    (hno : ¬ ∃ part, ChunkedTrailerPart ch s part ∧
      (part.length > b.maxTrailer ∨ FieldLineTooLong ch b.maxFieldLine part)) :
    ∃ ts, chunkedRun false b s = .done cb.content ts rest := by
  obtain ⟨sect, tl, hfr, hl, hfs, _⟩ := recv_framed h hrc
  obtain ⟨fs0, h0, _⟩ := parseFieldsFold_complete ch h false tl _ hfs
  have hbig : tooLarge b sect = false := by
    cases hb : tooLarge b sect with
    | false => rfl
    | true =>
      exact absurd ⟨sect, ctp_framed.mpr ⟨_, _, hfr, (partOf_complete h hl rest sect).mpr rfl⟩,
        (tooLarge_iff h b sect).mp hb⟩ hno
  refine ⟨fs0, ?_⟩
  rw [chunkedRun_frame, framed_fr_lim h hfr b hcl]
  show trailerRun false b cb.content (sect ++ bCR :: bLF :: rest) = _
  rw [tr_complete_client h hl, h0, hbig]
  simp

end

end ChunkedFacts

/-! ## The body by its framing -/

/-- The body of a message of kind `k`, read from the octets `s` after its head
(RFC 9112 6.3): the first `n` octets under Content-Length, the chunked body,
every octet until the close (never done before it), or nothing. A server
(`server`) applies its limits `b` to a chunked body; a client its trailer
limits (`chunkedRun`). -/
def bodyRun (server : Bool) (b : BodyLimits) : BodyKind → Bytes → ChunkRun
  | .length n, s => if n ≤ s.length then .done (s.take n) [] (s.drop n) else .more s
  | .chunked _, s => chunkedRun server b s
  | .untilClose _, s => .more s
  | .untilCloseOpaque, s => .more s
  | .none, s => .done [] [] s
  | .tunnel, s => .done [] [] s
  | .switched, s => .done [] [] s

/-! ## A request as a server reads it -/

/-- The checks a strict server makes of a complete head, each a `RequestErrorAt`
error with a required status when it fails (`Passed`; RFC 9112 3, 3.2, 5.1,
5.2; RFC 9110 4.2.1, 4.2.2, 5.4, 9.3.6). -/
def headMandatoryB (lim : Limits) (ch : Choices) (w start : Bytes) (fls : List Bytes)
    (rl : RequestLine) (fs : List Field) : Bool :=
  !targetLongB lim.maxTarget start && !(!start.isEmpty && fls.any wsColonLine) &&
    !(!start.isEmpty && hasFoldB fls) && hostOkB rl.version fs && !headerTooLargeB lim ch w &&
    match rl.target with
    | .authority _ p => connectPortValidB p
    | .absolute u => httpHostOkB u
    | _ => true

/-- The errors without a required status a decoding server raises on a complete
head, each the condition of its `RequestErrorAt` clause there: a method longer
than it implements (`methodTooLong`, RFC 9112 3), a major version other than 1
(`versionNotSupported`, RFC 9110 15.6.6), userinfo in an http(s) target
(`userinfo`, RFC 9110 4.2.4), chunked or compression parameters
(`chunkedParams`, `compressionParams`, RFC 9112 7.1, 7.2), a transfer coding it
does not understand: it decodes only chunked (`unknownCoding`, RFC 9112 6.1), a
Content-Length beyond the content it takes (`contentTooLarge`, RFC 9110
15.5.14). -/
def headOptionalB (lim : Limits) (ch : Choices) (rl : RequestLine) (fs : List Field)
    (kind : BodyKind) : Bool :=
  decide (rl.method.length > lim.maxMethod) || rl.version.major != 1 ||
    targetUserinfoB rl.target || chunkedHasParamsB fs || compressionHasParamsB fs ||
    !(codingsOf kind).all isChunked ||
    match kind with
    | .length n => decide (n > ch.maxContent)
    | _ => false

/-- The head a strict server accepts at the front of `w`: complete, decoded,
framed, every mandatory check passed and none of the optional errors it raises;
with its body kind and the octets after it. -/
def acceptedHead (lim : Limits) (ch : Choices) (w : Bytes) :
    Option (RequestLine × List Field × BodyKind × Bytes) :=
  match headOf ch true w with
  | .complete start fls ah =>
    match decodeHead start fls with
    | some (rl, fs) =>
      match framingF ch ⟨true, [], 0, fs⟩ with
      | .ok kind =>
        if headMandatoryB lim ch w start fls rl fs && !headOptionalB lim ch rl fs kind then
          some (rl, fs, kind, ah)
        else none
      | .error _ => none
    | none => none
  | _ => none

/-- The server's limits on a body (RFC 9110 5.4, 15.5.14). -/
def serverBody (lim : Limits) (ch : Choices) : BodyLimits :=
  ⟨ch.maxContent, lim.maxTrailer, lim.maxFieldLine⟩

/-- What a strict server reads from the octets `w` of a connection: the request
head it accepts (content and trailers empty), with its body read so far; or
nothing, while no head is accepted. -/
def readRequest (lim : Limits) (ch : Choices) (w : Bytes) : Option (Request × ChunkRun) :=
  (acceptedHead lim ch w).map fun (rl, fs, kind, ah) =>
    (⟨rl.method, rl.target, rl.version, fs, [], codingsOf kind, [], hostInfoOf rl.target fs⟩,
      bodyRun true (serverBody lim ch) kind ah)

/-- The errors without a required status a decoding server raises, as the spec
names them (`headOptionalB`, and the content limit of a chunked body). -/
def serverOptional : List RequestError :=
  [.methodTooLong, .versionNotSupported, .userinfo, .chunkedParams, .compressionParams,
    .unknownCoding, .contentTooLarge]

/-! ## A response as a client reads it -/

/-- What a strict client reads from the octets `w` answering a request with
method `method`: the response head (status-line, fields with each obs-fold
replaced by one SP, RFC 9112 5.2) with content and trailers empty, its body
kind, and the body read so far; or nothing while no head decodes. -/
def readResponse (ch : Choices) (b : BodyLimits) (method w : Bytes) :
    Option (Response × BodyKind × ChunkRun) :=
  match headOf ch false w with
  | .complete start fls ah =>
    match parseStatusLine start, parseFieldsFold fls with
    | some sl, some fs =>
      match framingF ch ⟨false, method, sl.code, fs⟩ with
      | .ok kind =>
        some (⟨sl.version, sl.code, sl.reason, fs, [], respCodingsOf kind, []⟩, kind,
          bodyRun false b kind ah)
      | .error _ => none
    | _, _ => none
  | _ => none

/-- What follows a response with head `r` and body kind `kind` on the
connection, the octets after it being `rest` (`none`: the body ran to the
close): RFC 9112 6.1, 6.3, 9.3; RFC 9110 7.8, 9.3.6 (`RecvResponse`). -/
def responseAfter (ch : Choices) (r : Response) (kind : BodyKind) (rest : Option Bytes) : After :=
  if r.version == http10 && decide (countOf r.headers (str "Transfer-Encoding") > 0) then .close
  else
    match kind, rest with
    | .tunnel, some x => .tunnel x
    | .switched, some x => .switched x
    | _, none => .close
    | _, some x => if persistsB ch r.version r.headers then .next x else .close

end Http1Spec.Ref
