import Http1RfcChunkLine

/-! # The chunk-size line, a byte at a time, against RFC 9112

The same reader as `Http1RfcChunkLine`, driven as `Bytewise::byte` drives it:
one octet at a time, the reader taking no octet once it is full (the decoder
gives it the octet a run stops before this way). Over every octet string the
statements here are total: the reader reads the line the octets start with,
refuses exactly the octets that start with none, and reads what
`chunk_size_line` wrote as its size.

* `chunk_line_bytes_decode`: a line the reader gives is a chunk-size line the
  octets start with (RFC 9112 7.1, 7.1.1, 2.2), of that size.
* `chunk_line_bytes_refuse`: the reader refuses only octets that start with no
  chunk-size line.
* `chunk_line_bytes_complete`: on octets that start with a chunk-size line,
  the reader gives that line's size.
* `chunk_size_line_bytes_round_trip`: on octets that start with what
  `chunk_size_line` wrote, the reader gives the size written. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open Http1Spec

set_option autoImplicit false

namespace Http1Rfc

open Http1ChunkLine (specBytes specByte specBytes_length Rel)

/-! ## The translated bytes and the spec's steps -/

theorem foldlM_byte {ch : Choices} {most : U64} :
    ∀ (l : List U8) (t : http1.chunk_line.ChunkLine) (a : Http1ChunkLineFacts.St),
      Rel ch most t a →
      ∃ t', List.foldlM http1.chunk_line.ChunkLine.Insts.Fictionet_codecParseBytewise.byte t l =
          ok t' ∧ Rel ch most t' (List.foldl (Http1ChunkLineFacts.step ch) a (specBytes l))
  | [], t, a, h => ⟨t, rfl, h⟩
  | b :: l, t, a, h => by
    obtain ⟨t1, h1, hr1⟩ := Http1ChunkLine.byte_spec h b
    obtain ⟨t', h', hr'⟩ := foldlM_byte l t1 _ hr1
    refine ⟨t', ?_, hr'⟩
    simpa [List.foldlM_cons, h1] using h'

theorem step_stays (ch : Choices) :
    ∀ (s : Http1ChunkLineFacts.St) (l : Bytes),
      (∀ g cr v, s ≠ .running g cr v) → List.foldl (Http1ChunkLineFacts.step ch) s l = s
  | _, [], _ => rfl
  | .done v, x :: l, _ => step_stays ch (.done v) l (fun _ _ _ h => by cases h)
  | .failed, x :: l, _ => step_stays ch .failed l (fun _ _ _ h => by cases h)
  | .running g cr v, _ :: _, h => absurd rfl (h g cr v)

theorem foldl_afeed (ch : Choices) :
    ∀ (s : Http1ChunkLineFacts.St) (l : Bytes),
      List.foldl (Http1ChunkLineFacts.step ch) s l = (Http1ChunkLineFacts.afeed ch s l).1
  | _, [] => by simp [Http1ChunkLineFacts.afeed]
  | .running g cr v, x :: l => by
    simp only [List.foldl_cons, Http1ChunkLineFacts.afeed]
    exact foldl_afeed ch _ l
  | .done v, x :: l => by
    simp only [Http1ChunkLineFacts.afeed]
    exact step_stays ch _ _ (fun _ _ _ h => by cases h)
  | .failed, x :: l => by
    simp only [Http1ChunkLineFacts.afeed]
    exact step_stays ch _ _ (fun _ _ _ h => by cases h)

/-- A fresh reader, after the octets `l`, stands for the spec reader after
them. -/
theorem fresh_after (ch : Choices) (most : U64) (s : http1.chunk_line.ChunkLine)
    (hs : http1.chunk_line.ChunkLine.new most (ch.bareCR == .replaceWithSP) = ok s) (l : List U8) :
    ∃ s1, List.foldlM http1.chunk_line.ChunkLine.Insts.Fictionet_codecParseBytewise.byte s l =
        ok s1 ∧ Rel ch most s1 (Http1ChunkLineFacts.afeed ch Http1ChunkLineFacts.init (specBytes l)).1 := by
  obtain ⟨s0, hs0, hrel⟩ := Http1ChunkLine.new_spec ch most _ rfl
  have hs0' : http1.chunk_line.ChunkLine.new most (ch.bareCR == .replaceWithSP) = ok s0 := hs0
  rw [hs0'] at hs
  simp only [ok.injEq] at hs
  subst hs
  obtain ⟨s1, h1, hr⟩ := foldlM_byte l s0 _ hrel
  rw [foldl_afeed] at hr
  exact ⟨s1, h1, hr⟩

/-- The spec reader's state after `l`, by the spec's verdict on `l`. -/
theorem afeed_cases (ch : Choices) (l : Bytes) :
    (∃ v, (Http1ChunkLineFacts.afeed ch Http1ChunkLineFacts.init l).1 = .done v ∧
        ∃ k, Http1ChunkLineFacts.outcome ch l = .line k v) ∨
    ((Http1ChunkLineFacts.afeed ch Http1ChunkLineFacts.init l).1 = .failed ∧
        ∃ k, Http1ChunkLineFacts.outcome ch l = .broken k) ∨
    ((∃ g cr v, (Http1ChunkLineFacts.afeed ch Http1ChunkLineFacts.init l).1 = .running g cr v) ∧
        Http1ChunkLineFacts.outcome ch l = .viable) := by
  rw [Http1ChunkLineFacts.afeed_outcome]
  cases hf : Http1ChunkLineFacts.afeed ch Http1ChunkLineFacts.init l with
  | mk s rest =>
    cases s with
    | done v => exact Or.inl ⟨v, rfl, _, rfl⟩
    | failed => exact Or.inr (Or.inl ⟨rfl, _, rfl⟩)
    | running g cr v => exact Or.inr (Or.inr ⟨⟨g, cr, v, rfl⟩, rfl⟩)

/-! ## Decode -/

/-- RFC 9112 7.1, 7.1.1, 2.2: when a fresh translated reader, given the octets
`l` a byte at a time, gives a line, `l` starts with a chunk-size line: `raw`
then CRLF, `raw` holding no LF, read as `line` after the recipient's bare-CR
choice, `line` being `chunk-size [ chunk-ext ]` (BWS allowed) of that size.
The size is exact up to the reader's limit `most`, and `TooLarge` above it. -/
theorem chunk_line_bytes_decode (ch : Choices) (most : U64) (s s1 s2 : http1.chunk_line.ChunkLine)
    (hs : http1.chunk_line.ChunkLine.new most (ch.bareCR == .replaceWithSP) = ok s)
    (l : List U8)
    (hfold : List.foldlM http1.chunk_line.ChunkLine.Insts.Fictionet_codecParseBytewise.byte s l =
      ok s1)
    (v : http1.chunk_line.ChunkSize)
    (hnext : http1.chunk_line.ChunkLine.Insts.Fictionet_codecMachineSourceResultFedChunkSizeChunkLineError.next
      s1 = ok (some (.Ok (.Last v)), s2)) :
    ∃ raw line rest size exts,
      l.map (fun b : U8 => UInt8.ofNat b.val) = raw ++ CRLF ++ rest ∧ bLF ∉ raw ∧
      NormCR ch raw line ∧ ChunkSizeLine BWS line size exts ∧
      ((size ≤ most.val ∧ ∃ x : U64, v = .Exact x ∧ x.val = size) ∨
        (most.val < size ∧ v = .TooLarge)) := by
  obtain ⟨t, ht, hrel⟩ := fresh_after ch most s hs l
  rw [hfold] at ht
  simp only [ok.injEq] at ht
  subst ht
  rw [Http1ChunkLine.next_eq] at hnext
  simp only [ok.injEq, Prod.mk.injEq] at hnext
  rcases afeed_cases ch (specBytes l) with ⟨w, hw, k, ho⟩ | ⟨hw, _⟩ | ⟨⟨g, cr, w, hw⟩, _⟩
  · rw [hw] at hrel
    rw [hrel.2] at hnext
    simp only [Option.some.injEq, core.result.Result.Ok.injEq, parse.Fed.Last.injEq] at hnext
    obtain ⟨hk, raw, line, exts, he, hl, hc, hz⟩ := outcome_line ho
    refine ⟨raw, line, (specBytes l).drop k, w, exts, ?_, hl, hc, hz, ?_⟩
    · show specBytes l = _
      rw [← he, List.take_append_drop]
    · rw [← hnext.1]
      rcases sizeOf_cases most w with ⟨h1, x, h2, h3⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, x, h2, h3⟩
      · exact Or.inr ⟨h1, h2⟩
  · rw [hw] at hrel
    rw [hrel.2] at hnext
    cases hnext.1
  · rw [hw] at hrel
    rw [hrel.2.2.2.1] at hnext
    cases hnext.1

/-! ## Reject -/

/-- RFC 9112 7.1, 2.2: when a fresh translated reader, given the octets `l` a
byte at a time, refuses, it refuses with `Malformed`, and `l` starts with no
chunk-size line. -/
theorem chunk_line_bytes_refuse (ch : Choices) (most : U64) (s s1 s2 : http1.chunk_line.ChunkLine)
    (hs : http1.chunk_line.ChunkLine.new most (ch.bareCR == .replaceWithSP) = ok s)
    (l : List U8)
    (hfold : List.foldlM http1.chunk_line.ChunkLine.Insts.Fictionet_codecParseBytewise.byte s l =
      ok s1)
    (e : http1.chunk_line.ChunkLineError)
    (hnext : http1.chunk_line.ChunkLine.Insts.Fictionet_codecMachineSourceResultFedChunkSizeChunkLineError.next
      s1 = ok (some (.Err e), s2)) :
    e = .Malformed ∧
      ¬ ∃ raw line rest size exts,
        l.map (fun b : U8 => UInt8.ofNat b.val) = raw ++ CRLF ++ rest ∧ bLF ∉ raw ∧
        NormCR ch raw line ∧ ChunkSizeLine BWS line size exts := by
  obtain ⟨t, ht, hrel⟩ := fresh_after ch most s hs l
  rw [hfold] at ht
  simp only [ok.injEq] at ht
  subst ht
  rw [Http1ChunkLine.next_eq] at hnext
  simp only [ok.injEq, Prod.mk.injEq] at hnext
  rcases afeed_cases ch (specBytes l) with ⟨w, hw, _⟩ | ⟨hw, k, ho⟩ | ⟨⟨g, cr, w, hw⟩, _⟩
  · rw [hw] at hrel
    rw [hrel.2] at hnext
    cases hnext.1
  · rw [hw] at hrel
    rw [hrel.2] at hnext
    simp only [Option.some.injEq, core.result.Result.Err.injEq] at hnext
    refine ⟨hnext.1.symm, ?_⟩
    rintro ⟨raw, line, rest, size, exts, he, hl, hc, hz⟩
    have hno := outcome_not_line (ch := ch) (l := specBytes l)
      (fun n sz h => by rw [ho] at h; cases h)
    apply hno
    have he' : specBytes l = raw ++ CRLF ++ rest := he
    refine ⟨raw.length + 2, size, ?_, raw, line, exts, ?_, hl, hc, hz⟩
    · rw [he']; simp [CRLF]
    · rw [he']; exact List.take_left' (by simp [CRLF])
  · rw [hw] at hrel
    rw [hrel.2.2.2.1] at hnext
    cases hnext.1

/-! ## Complete -/

/-- RFC 9112 7.1, 7.1.1, 2.2: on octets `l` that start with a chunk-size line
of size `size`, a fresh translated reader given them a byte at a time gives a
line, and its size is `size`: exact up to the reader's limit, `TooLarge` above
it. -/
theorem chunk_line_bytes_complete (ch : Choices) (most : U64) (s : http1.chunk_line.ChunkLine)
    (hs : http1.chunk_line.ChunkLine.new most (ch.bareCR == .replaceWithSP) = ok s)
    (l : List U8) (raw line rest : Bytes) (size : Nat) (exts : List ChunkExt)
    (hl : l.map (fun b : U8 => UInt8.ofNat b.val) = raw ++ CRLF ++ rest) (hlf : bLF ∉ raw)
    (hc : NormCR ch raw line) (hz : ChunkSizeLine BWS line size exts) :
    ∃ s1 s2 v,
      List.foldlM http1.chunk_line.ChunkLine.Insts.Fictionet_codecParseBytewise.byte s l = ok s1 ∧
      http1.chunk_line.ChunkLine.Insts.Fictionet_codecMachineSourceResultFedChunkSizeChunkLineError.next s1 =
        ok (some (.Ok (.Last v)), s2) ∧
      ((size ≤ most.val ∧ ∃ x : U64, v = .Exact x ∧ x.val = size) ∨
        (most.val < size ∧ v = .TooLarge)) := by
  obtain ⟨t, ht, hrel⟩ := fresh_after ch most s hs l
  have hl' : specBytes l = raw ++ CRLF ++ rest := hl
  have hK : raw.length + 2 ≤ (specBytes l).length := by rw [hl']; simp [CRLF]
  have hline : Http1ChunkLineFacts.LineOk ch ((specBytes l).take (raw.length + 2)) size := by
    refine ⟨raw, line, exts, ?_, hlf, hc, hz⟩
    rw [hl']; exact List.take_left' (by simp [CRLF])
  rcases afeed_cases ch (specBytes l) with ⟨w, hw, k, ho⟩ | ⟨_, k, ho⟩ | ⟨_, ho⟩
  · rw [hw] at hrel
    obtain ⟨hk, hlk⟩ := outcome_line ho
    obtain ⟨-, hws⟩ := Http1ChunkLineFacts.line_unique hk hK hlk hline
    subst hws
    refine ⟨t, { t with out := none }, Http1ChunkLine.sizeOf most w, ht, ?_, ?_⟩
    · rw [Http1ChunkLine.next_eq, hrel.2]
    · rcases sizeOf_cases most w with ⟨h1, x, h2, h3⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, x, h2, h3⟩
      · exact Or.inr ⟨h1, h2⟩
  · exact absurd ⟨_, _, hK, hline⟩ (outcome_not_line (fun n sz h => by rw [ho] at h; cases h))
  · exact absurd ⟨_, _, hK, hline⟩ (outcome_not_line (fun n sz h => by rw [ho] at h; cases h))

/-! ## Round trip -/

/-- RFC 9112 7.1: on octets that start with what `chunk_size_line` wrote, a
fresh translated reader (either bare-CR choice, any limit) given them a byte
at a time gives a line of the size written: exact up to its limit, `TooLarge`
above it. -/
theorem chunk_size_line_bytes_round_trip (out : Slice U8) (size : U64) (len : Usize)
    (out' : Slice U8) (h : http1.encoder.chunk_size_line out size = ok (some len, out'))
    (ch : Choices) (most : U64) (s : http1.chunk_line.ChunkLine)
    (hs : http1.chunk_line.ChunkLine.new most (ch.bareCR == .replaceWithSP) = ok s)
    (l : List U8) (hl : out'.val.take len.val <+: l) :
    ∃ s1 s2 v,
      List.foldlM http1.chunk_line.ChunkLine.Insts.Fictionet_codecParseBytewise.byte s l = ok s1 ∧
      http1.chunk_line.ChunkLine.Insts.Fictionet_codecMachineSourceResultFedChunkSizeChunkLineError.next s1 =
        ok (some (.Ok (.Last v)), s2) ∧
      ((size.val ≤ most.val ∧ ∃ x : U64, v = .Exact x ∧ x.val = size.val) ∨
        (most.val < size.val ∧ v = .TooLarge)) := by
  obtain ⟨_, line, hw, hz, hcr, hlf⟩ := chunk_size_line_encode out size len out' h
  obtain ⟨rest, hrest⟩ := hl
  have hmap : l.map (fun b : U8 => UInt8.ofNat b.val) = line ++ CRLF ++
      rest.map (fun b : U8 => UInt8.ofNat b.val) := by
    rw [← hrest, List.map_append, hw]
  obtain ⟨sz, ext, he, hsz, hv, hext⟩ := hz
  obtain ⟨parts, hp, hparts⟩ := hext
  cases hparts
  simp only [concat, List.foldr_nil] at hp
  subst hp
  have hzB : ChunkSizeLine BWS line size.val [] := ⟨sz, [], he, hsz, hv, ⟨[], rfl, .nil⟩⟩
  have hnorm : NormCR ch line line := by
    unfold NormCR
    cases ch.bareCR
    · exact ⟨hcr, rfl⟩
    · simp only
      conv_lhs => rw [← List.map_id line]
      apply List.map_congr_left
      intro x hx
      have : (x == bCR) = false := by
        cases hxc : x == bCR
        · rfl
        · have hx' : x = bCR := by simpa using hxc
          exact absurd (hx' ▸ hx) hcr
      simp [this]
  exact chunk_line_bytes_complete ch most s hs l line line _ size.val [] hmap hlf hnorm hzB

#print axioms chunk_line_bytes_decode
#print axioms chunk_line_bytes_refuse
#print axioms chunk_line_bytes_complete
#print axioms chunk_size_line_bytes_round_trip

end Http1Rfc
