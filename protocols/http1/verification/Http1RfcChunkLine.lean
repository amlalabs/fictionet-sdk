import Http1ChunkLine
import Http1BridgeEncoder

/-! # The chunk-size line, against RFC 9112

The translated chunk-size line reader (`chunk_line.rs`) and writer
(`encoder.rs`'s `chunk_size_line`) against the spec's own rules: the
chunk-size line `chunk-size [ chunk-ext ] CRLF` (`ChunkSizeLine`, RFC 9112
7.1, 7.1.1) after the recipient's bare-CR handling (`NormCR`, RFC 9112 2.2).
Each statement names only translated functions and `Http1Spec`'s definitions.

* `chunk_line_decode`: a line the reader gives is a chunk-size line of that
  size (exact up to the reader's limit, otherwise `TooLarge`).
* `chunk_line_refuse`: the reader refuses only octets that no chunk-size line
  starts with.
* `chunk_line_complete`: on octets that start with a chunk-size line the
  reader never refuses, and a line it gives is that one.
* `chunk_size_line_encode`: the writer writes `chunk-size CRLF` of the size,
  with no extension and no BWS, as a sender generates it (RFC 9110 5.6.3).
* `chunk_size_line_round_trip`: the reader reads what the writer wrote as
  its size. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open CodecMeaning
open Http1Spec

set_option autoImplicit false

namespace Http1Rfc

open Http1ChunkLine (chunkLineParser specBytes specByte specBytes_length)

/-! ## The spec's verdict on a prefix -/

theorem outcome_line {ch : Choices} {l : Bytes} {n size : Nat}
    (h : Http1ChunkLineFacts.outcome ch l = .line n size) :
    n ≤ l.length ∧ Http1ChunkLineFacts.LineOk ch (l.take n) size := by
  unfold Http1ChunkLineFacts.outcome at h
  split at h
  · rename_i hx
    simp only [Http1ChunkLineFacts.Outcome.line.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Classical.choose_spec (Classical.choose_spec hx)
  · split at h <;> cases h

theorem outcome_not_line {ch : Choices} {l : Bytes}
    (h : ∀ n size, Http1ChunkLineFacts.outcome ch l ≠ .line n size) :
    ¬ ∃ n size, n ≤ l.length ∧ Http1ChunkLineFacts.LineOk ch (l.take n) size := by
  intro hx
  apply h (Classical.choose hx) (Classical.choose (Classical.choose_spec hx))
  unfold Http1ChunkLineFacts.outcome
  split
  · rfl
  · contradiction

open Classical in
theorem outcome_broken {ch : Choices} {l : Bytes} {n : Nat}
    (h : Http1ChunkLineFacts.outcome ch l = .broken n) :
    ¬ Http1ChunkLineFacts.Viable ch (l.take n) := by
  unfold Http1ChunkLineFacts.outcome at h
  split at h
  · cases h
  · split at h
    · cases h
    · simp only [Http1ChunkLineFacts.Outcome.broken.injEq] at h
      subst h
      exact Nat.find_spec (p := fun k => ¬ Http1ChunkLineFacts.Viable ch (l.take k)) _

theorem outcome_viable {ch : Choices} {l : Bytes}
    (h : Http1ChunkLineFacts.outcome ch l = .viable) : Http1ChunkLineFacts.Viable ch l := by
  unfold Http1ChunkLineFacts.outcome at h
  split at h
  · cases h
  · split at h
    · assumption
    · cases h

/-! ## One run of the reader, then `next` -/

theorem new_given {most : U64} {mode : Bool} {s : http1.chunk_line.ChunkLine}
    (hs : http1.chunk_line.ChunkLine.new most mode = ok s) : s.given = false := by
  unfold http1.chunk_line.ChunkLine.new http1.numeral.Numeral.new at hs
  simp only [bind_ok, ok.injEq] at hs
  subst hs
  rfl

theorem next_eq_parser (s : http1.chunk_line.ChunkLine) :
    chunkLineParser.next s =
      http1.chunk_line.ChunkLine.Insts.Fictionet_codecMachineSourceResultFedChunkSizeChunkLineError.next s :=
  rfl

/-- What `next` gives after one run of a fresh reader over `r`, by the spec's
verdict on the octets the run took. -/
theorem run_next (ch : Choices) (most : U64) (s s1 s2 : http1.chunk_line.ChunkLine)
    (hs : http1.chunk_line.ChunkLine.new most (ch.bareCR == .replaceWithSP) = ok s)
    (r : Slice U8) (n : Usize)
    (hrun : http1.chunk_line.ChunkLine.Insts.Fictionet_codecParseBytewise.run s r = ok (n, s1))
    (o : Option (core.result.Result (parse.Fed http1.chunk_line.ChunkSize)
      http1.chunk_line.ChunkLineError))
    (hnext : http1.chunk_line.ChunkLine.Insts.Fictionet_codecMachineSourceResultFedChunkSizeChunkLineError.next
      s1 = ok (o, s2)) :
    n.val ≤ r.val.length ∧
    ((∃ v, Http1ChunkLineFacts.outcome ch (specBytes (r.val.take n.val)) = .line n.val v ∧
        o = some (.Ok (.Last (Http1ChunkLine.sizeOf most v)))) ∨
     (Http1ChunkLineFacts.outcome ch (specBytes (r.val.take n.val)) = .broken n.val ∧
        o = some (.Err .Malformed)) ∨
     (Http1ChunkLineFacts.outcome ch (specBytes (r.val.take n.val)) = .viable ∧ o = none)) := by
  have hreads := Http1ChunkLine.chunk_line_reads ch most _ rfl s hs
  have hfull : chunkLineParser.full s = false := by
    rw [Http1ChunkLine.parser_full, new_given hs]
  obtain ⟨n', t1, hrun', hn', hfeed⟩ := hreads.lawful.run_eq s .start hfull r
  have hrun2 : chunkLineParser.bytes.run s r = ok (n, s1) := hrun
  rw [hrun2] at hrun'
  simp only [ok.injEq, Prod.mk.injEq] at hrun'
  obtain ⟨rfl, rfl⟩ := hrun'
  refine ⟨hn', ?_⟩
  have hlen : (r.val.take n.val).length = n.val := by simp [List.length_take]; omega
  have hm := hreads.meets (r.val.take n.val)
  rw [← next_eq_parser] at hnext
  unfold Http1ChunkLine.chunkLineReads at hm
  cases ho : Http1ChunkLineFacts.outcome ch (specBytes (r.val.take n.val)) with
  | line k v =>
    rw [ho] at hm
    obtain ⟨hk, t1, t2, hf, _, hx⟩ := hm
    rw [hfeed] at hf
    simp only [Prod.mk.injEq] at hf
    obtain ⟨rfl, hd⟩ := hf
    have hkn : k = n.val := by
      have := congrArg List.length hd
      simp only [List.length_drop, List.length_nil] at this
      omega
    subst hkn
    rw [hnext] at hx
    simp only [ok.injEq, Prod.mk.injEq] at hx
    exact Or.inl ⟨v, rfl, hx.1⟩
  | broken k =>
    rw [ho] at hm
    obtain ⟨hk, t1, t2, hf, _, hx⟩ := hm
    rw [hfeed] at hf
    simp only [Prod.mk.injEq] at hf
    obtain ⟨rfl, hd⟩ := hf
    have hkn : k = n.val := by
      have := congrArg List.length hd
      simp only [List.length_drop, List.length_nil] at this
      omega
    subst hkn
    rw [hnext] at hx
    simp only [ok.injEq, Prod.mk.injEq] at hx
    exact Or.inr (Or.inl ⟨rfl, hx.1⟩)
  | viable =>
    rw [ho] at hm
    obtain ⟨t1, hf, _, hx, _⟩ := hm
    rw [hfeed] at hf
    simp only [Prod.mk.injEq] at hf
    obtain ⟨rfl, -⟩ := hf
    rw [hnext] at hx
    simp only [ok.injEq, Prod.mk.injEq] at hx
    exact Or.inr (Or.inr ⟨rfl, hx.1⟩)

theorem sizeOf_cases (most : U64) (v : Nat) :
    (v ≤ most.val ∧ ∃ x : U64, Http1ChunkLine.sizeOf most v = .Exact x ∧ x.val = v) ∨
      (most.val < v ∧ Http1ChunkLine.sizeOf most v = .TooLarge) := by
  unfold Http1ChunkLine.sizeOf
  by_cases h : v ≤ most.val
  · refine Or.inl ⟨h, ⟨BitVec.ofNat 64 v⟩, by simp [h], ?_⟩
    have hb : most.val < 18446744073709551616 := by scalar_tac
    show (BitVec.ofNat 64 v).toNat = v
    simp only [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  · exact Or.inr ⟨by omega, by simp [h]⟩

/-! ## Decode -/

/-- RFC 9112 7.1, 7.1.1, 2.2: a chunk-size line that a fresh translated reader
gives after a run over `r` is a chunk-size line: the octets the run took are
`raw` then CRLF, `raw` holds no LF, it reads as `line` after the recipient's
bare-CR choice, and `line` is `chunk-size [ chunk-ext ]` (BWS allowed, RFC 9110
5.6.3) of that size. The size is exact up to the reader's limit `most`, and
`TooLarge` above it. -/
theorem chunk_line_decode (ch : Choices) (most : U64) (s s1 s2 : http1.chunk_line.ChunkLine)
    (hs : http1.chunk_line.ChunkLine.new most (ch.bareCR == .replaceWithSP) = ok s)
    (r : Slice U8) (n : Usize)
    (hrun : http1.chunk_line.ChunkLine.Insts.Fictionet_codecParseBytewise.run s r = ok (n, s1))
    (v : http1.chunk_line.ChunkSize)
    (hnext : http1.chunk_line.ChunkLine.Insts.Fictionet_codecMachineSourceResultFedChunkSizeChunkLineError.next
      s1 = ok (some (.Ok (.Last v)), s2)) :
    ∃ raw line size exts,
      (r.val.take n.val).map (fun b : U8 => UInt8.ofNat b.val) = raw ++ CRLF ∧ bLF ∉ raw ∧
      NormCR ch raw line ∧ ChunkSizeLine BWS line size exts ∧
      ((size ≤ most.val ∧ ∃ x : U64, v = .Exact x ∧ x.val = size) ∨
        (most.val < size ∧ v = .TooLarge)) := by
  obtain ⟨hn, h | h | h⟩ := run_next ch most s s1 s2 hs r n hrun _ hnext
  · obtain ⟨size, ho, hv⟩ := h
    obtain ⟨_, raw, line, exts, he, hl, hc, hz⟩ := outcome_line ho
    have hlen : (specBytes (r.val.take n.val)).length = n.val := by
      rw [specBytes_length]; simp [List.length_take]; omega
    rw [List.take_of_length_le (by omega)] at he
    simp only [Option.some.injEq, core.result.Result.Ok.injEq, parse.Fed.Last.injEq] at hv
    subst hv
    refine ⟨raw, line, size, exts, he, hl, hc, hz, ?_⟩
    rcases sizeOf_cases most size with ⟨h1, x, h2, h3⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, x, h2, h3⟩
    · exact Or.inr ⟨h1, h2⟩
  · cases h.2
  · cases h.2

/-! ## Reject -/

/-- RFC 9112 7.1, 2.2: when a fresh translated reader refuses after a run over
`r`, it refuses with `Malformed`, and no chunk-size line starts with the octets
the run took: no octets after them make a line. -/
theorem chunk_line_refuse (ch : Choices) (most : U64) (s s1 s2 : http1.chunk_line.ChunkLine)
    (hs : http1.chunk_line.ChunkLine.new most (ch.bareCR == .replaceWithSP) = ok s)
    (r : Slice U8) (n : Usize)
    (hrun : http1.chunk_line.ChunkLine.Insts.Fictionet_codecParseBytewise.run s r = ok (n, s1))
    (e : http1.chunk_line.ChunkLineError)
    (hnext : http1.chunk_line.ChunkLine.Insts.Fictionet_codecMachineSourceResultFedChunkSizeChunkLineError.next
      s1 = ok (some (.Err e), s2)) :
    e = .Malformed ∧
      ¬ ∃ ext raw line size exts,
        (r.val.take n.val).map (fun b : U8 => UInt8.ofNat b.val) ++ ext = raw ++ CRLF ∧
        bLF ∉ raw ∧ NormCR ch raw line ∧ ChunkSizeLine BWS line size exts := by
  obtain ⟨hn, h | h | h⟩ := run_next ch most s s1 s2 hs r n hrun _ hnext
  · obtain ⟨_, _, hv⟩ := h; cases hv
  · obtain ⟨ho, hv⟩ := h
    simp only [Option.some.injEq, core.result.Result.Err.injEq] at hv
    refine ⟨hv, ?_⟩
    have hb := outcome_broken ho
    have hlen : (specBytes (r.val.take n.val)).length = n.val := by
      rw [specBytes_length]; simp [List.length_take]; omega
    rw [List.take_of_length_le (by omega)] at hb
    rintro ⟨ext, raw, line, size, exts, h1, h2, h3, h4⟩
    exact hb ⟨ext, size, raw, line, exts, h1, h2, h3, h4⟩
  · cases h.2

/-! ## Complete -/

/-- RFC 9112 7.1, 7.1.1, 2.2: on octets `r` that start with a chunk-size line
(`raw` then CRLF, as in `chunk_line_decode`), a fresh translated reader never
refuses after a run, and when it gives a line, the run took exactly that line
and the size is its size. -/
theorem chunk_line_complete (ch : Choices) (most : U64) (s s1 s2 : http1.chunk_line.ChunkLine)
    (hs : http1.chunk_line.ChunkLine.new most (ch.bareCR == .replaceWithSP) = ok s)
    (r : Slice U8) (raw line rest : Bytes) (size : Nat) (exts : List ChunkExt)
    (hr : r.val.map (fun b : U8 => UInt8.ofNat b.val) = raw ++ CRLF ++ rest) (hl : bLF ∉ raw)
    (hc : NormCR ch raw line) (hz : ChunkSizeLine BWS line size exts)
    (n : Usize)
    (hrun : http1.chunk_line.ChunkLine.Insts.Fictionet_codecParseBytewise.run s r = ok (n, s1))
    (o : Option (core.result.Result (parse.Fed http1.chunk_line.ChunkSize)
      http1.chunk_line.ChunkLineError))
    (hnext : http1.chunk_line.ChunkLine.Insts.Fictionet_codecMachineSourceResultFedChunkSizeChunkLineError.next
      s1 = ok (o, s2)) :
    o = none ∨
      (n.val = raw.length + 2 ∧
        ((size ≤ most.val ∧ ∃ x : U64, o = some (.Ok (.Last (.Exact x))) ∧ x.val = size) ∨
          (most.val < size ∧ o = some (.Ok (.Last .TooLarge))))) := by
  have hr' : specBytes r.val = raw ++ CRLF ++ rest := hr
  set K := raw.length + 2 with hK
  have hKl : K ≤ (specBytes r.val).length := by
    rw [hr']; simp [CRLF]; omega
  have hline : Http1ChunkLineFacts.LineOk ch ((specBytes r.val).take K) size := by
    refine ⟨raw, line, exts, ?_, hl, hc, hz⟩
    rw [hr']; exact List.take_left' (by simp [CRLF, hK])
  obtain ⟨hn, h | h | h⟩ := run_next ch most s s1 s2 hs r n hrun o hnext
  · obtain ⟨v, ho, hv⟩ := h
    obtain ⟨hk, hlk⟩ := outcome_line ho
    have hpre : (specBytes (r.val.take n.val)).take n.val = (specBytes r.val).take n.val := by
      simp [specBytes, List.map_take]
    rw [hpre] at hlk
    have hlen : n.val ≤ (specBytes r.val).length := by rw [specBytes_length]; exact hn
    obtain ⟨hkn, hvs⟩ := Http1ChunkLineFacts.line_unique hlen hKl hlk hline
    subst hvs
    refine Or.inr ⟨hkn, ?_⟩
    rw [hv]
    rcases sizeOf_cases most v with ⟨h1, x, h2, h3⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, x, by rw [h2], h3⟩
    · exact Or.inr ⟨h1, by rw [h2]⟩
  · exfalso
    obtain ⟨ho, -⟩ := h
    have hb := outcome_broken ho
    have hlen : (specBytes (r.val.take n.val)).length = n.val := by
      rw [specBytes_length]; simp [List.length_take]; omega
    rw [List.take_of_length_le (by omega)] at hb
    have hpre : specBytes (r.val.take n.val) = (specBytes r.val).take n.val := by
      simp [specBytes, List.map_take]
    rw [hpre] at hb
    by_cases hnK : n.val ≤ K
    · apply hb
      refine ⟨((specBytes r.val).take K).drop n.val, size, ?_⟩
      have : (specBytes r.val).take n.val ++ ((specBytes r.val).take K).drop n.val =
          (specBytes r.val).take K := by
        conv_rhs => rw [← List.take_append_drop n.val ((specBytes r.val).take K)]
        rw [List.take_take, Nat.min_eq_left hnK]
      rw [this]
      exact hline
    · -- the run took the whole line and more: the spec's verdict is that line
      have hno := outcome_not_line (l := (specBytes r.val).take n.val) (ch := ch)
        (fun k sz hk => by rw [← hpre, ho] at hk; cases hk)
      apply hno
      refine ⟨K, size, ?_, ?_⟩
      · simp [List.length_take]; omega
      · rw [List.take_take, Nat.min_eq_left (by omega)]
        exact hline
  · exact Or.inl h.2

/-! ## Encode -/

/-- RFC 9112 7.1, RFC 9110 5.6.3: when `chunk_size_line` writes, the octets it
wrote are `line` then CRLF, with `line` the chunk-size of `size` as a sender
generates it: hex digits, no chunk extension, no BWS. -/
theorem chunk_size_line_encode (out : Slice U8) (size : U64) (len : Usize) (out' : Slice U8)
    (h : http1.encoder.chunk_size_line out size = ok (some len, out')) :
    len.val ≤ out'.val.length ∧
    ∃ line, (out'.val.take len.val).map (fun b : U8 => UInt8.ofNat b.val) = line ++ CRLF ∧
      ChunkSizeLine (lit []) line size.val [] ∧ bCR ∉ line ∧ bLF ∉ line := by
  obtain ⟨w, r, hr, hw, hov, hlen⟩ := Http1Bridge.Encoder.chunk_size_line_spec out size
  rw [h] at hr
  simp only [ok.injEq] at hr
  subst hr
  simp only at hov hlen
  split at hlen
  · rename_i hfit
    simp only [Option.map_some, Option.some.injEq] at hlen
    have htake : out'.val.take len.val = w := by
      rw [hov, hlen]
      unfold Http1Bridge.overwrite
      simp only [Nat.zero_add, hfit, ↓reduceIte, List.take_zero, List.nil_append]
      simp
    have hle : len.val ≤ out'.val.length := by
      have := congrArg List.length htake
      simp only [List.length_take] at this
      omega
    refine ⟨hle, Http1Spec.Ref.renderChunkSize size.val, ?_, Http1Spec.Ref.renderChunkSize_ok _, ?_⟩
    · rw [htake]; exact hw
    · obtain ⟨sz, ext, he, hsz, _, _⟩ := Http1Spec.Ref.renderChunkSize_ok size.val
      have hall := ((Http1Spec.Ref.repMin_oneOf_iff isHexdig 1 sz).mp hsz).2
      obtain ⟨parts, hp, hparts⟩ : ChunkExts (lit []) ext [] := by assumption
      cases hparts
      simp only [concat, List.foldr_nil] at hp
      subst hp
      rw [List.append_nil] at he
      rw [he]
      refine ⟨fun hm => ?_, fun hm => ?_⟩
      · have := List.all_eq_true.mp hall _ hm; exact absurd this (by decide)
      · have := List.all_eq_true.mp hall _ hm; exact absurd this (by decide)
  · simp at hlen

/-- RFC 9112 7.1: `chunk_size_line` of size zero, as the encoder ends a
chunked body, writes a `last-chunk` line, `1*("0")` with no extension, then
CRLF. -/
theorem chunk_size_line_last (out : Slice U8) (len : Usize) (out' : Slice U8)
    (h : http1.encoder.chunk_size_line out 0#u64 = ok (some len, out')) :
    ∃ line, (out'.val.take len.val).map (fun b : U8 => UInt8.ofNat b.val) = line ++ CRLF ∧
      LastChunkLine (lit []) line [] := by
  obtain ⟨w, r, hr, hw, hov, hlen⟩ := Http1Bridge.Encoder.chunk_size_line_spec out 0#u64
  rw [h] at hr
  simp only [ok.injEq] at hr
  subst hr
  simp only at hov hlen
  split at hlen
  · rename_i hfit
    simp only [Option.map_some, Option.some.injEq] at hlen
    have htake : out'.val.take len.val = w := by
      rw [hov, hlen]
      unfold Http1Bridge.overwrite
      simp only [Nat.zero_add, hfit, ↓reduceIte, List.take_zero, List.nil_append]
      simp
    refine ⟨Http1Spec.Ref.renderChunkSize 0, ?_, Http1Spec.Ref.renderChunkSize_last⟩
    rw [htake]; exact hw
  · simp at hlen

/-! ## Round trip -/

/-- RFC 9112 7.1: what `chunk_size_line` writes, a fresh translated reader
(either bare-CR choice, any limit) reads as that size: after a run over octets
that start with it, the reader never refuses, and when it gives a line the run
took exactly what was written and the size is the one written (`TooLarge` only
above the reader's limit). -/
theorem chunk_size_line_round_trip (out : Slice U8) (size : U64) (len : Usize) (out' : Slice U8)
    (h : http1.encoder.chunk_size_line out size = ok (some len, out'))
    (ch : Choices) (most : U64) (s s1 s2 : http1.chunk_line.ChunkLine)
    (hs : http1.chunk_line.ChunkLine.new most (ch.bareCR == .replaceWithSP) = ok s)
    (r : Slice U8) (hr : out'.val.take len.val <+: r.val) (n : Usize)
    (hrun : http1.chunk_line.ChunkLine.Insts.Fictionet_codecParseBytewise.run s r = ok (n, s1))
    (o : Option (core.result.Result (parse.Fed http1.chunk_line.ChunkSize)
      http1.chunk_line.ChunkLineError))
    (hnext : http1.chunk_line.ChunkLine.Insts.Fictionet_codecMachineSourceResultFedChunkSizeChunkLineError.next
      s1 = ok (o, s2)) :
    o = none ∨
      (n.val = len.val ∧
        ((size.val ≤ most.val ∧ ∃ x : U64, o = some (.Ok (.Last (.Exact x))) ∧ x.val = size.val) ∨
          (most.val < size.val ∧ o = some (.Ok (.Last .TooLarge))))) := by
  obtain ⟨hle, line, hw, hz, hcr, hlf⟩ := chunk_size_line_encode out size len out' h
  obtain ⟨rest, hrest⟩ := hr
  have hmap : r.val.map (fun b : U8 => UInt8.ofNat b.val) = line ++ CRLF ++
      rest.map (fun b : U8 => UInt8.ofNat b.val) := by
    rw [← hrest, List.map_append, hw]
  have hwl : (out'.val.take len.val).length = len.val := by
    simp only [List.length_take]; omega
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
  have hc := chunk_line_complete ch most s s1 s2 hs r line line _ size.val [] hmap hlf hnorm hzB
    n hrun o hnext
  rcases hc with hc | ⟨hn, hc⟩
  · exact Or.inl hc
  · refine Or.inr ⟨?_, hc⟩
    rw [hn]
    have := congrArg List.length hw
    simp only [List.length_map, List.length_append, CRLF, List.length_cons, List.length_nil] at this
    rw [← hwl]; omega

#print axioms chunk_line_decode
#print axioms chunk_line_refuse
#print axioms chunk_line_complete
#print axioms chunk_size_line_encode
#print axioms chunk_size_line_last
#print axioms chunk_size_line_round_trip

end Http1Rfc
