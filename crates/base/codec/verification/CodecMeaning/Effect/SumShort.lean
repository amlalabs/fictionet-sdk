module

public import FictionetCodec.Groups.checksum_le_pair
public import CodecMeaning.Effect.SpanAt
public import CodecMeaning.Effect.AddWords
public import CodecMeaning.Effect.SumTail
public import CodecMeaning.Effect.SumRest
import Library
public import FictionetCodec.Groups.checksum_sum_rest
public import FictionetCodec.Groups.checksum_sum_short
public import FictionetCodec.Groups.checksum_sum_tail
import all FictionetCodec.Groups.checksum_sum_short

/-! # `checksum::sum_short`, the one place proofs read it

`sum_short` sums a slice shorter than 128 bytes: if at least 64 bytes are
present it adds 64 bytes with `add_words` and finishes via `sum_tail` or
`sum_rest`; otherwise it tries a 40-byte prefix (returning directly at length
40, or finishing with `sum_rest`), or falls through to `sum_rest` from zero.

`sum_short_effect` states every branch as `SumShortRun`. This is the only file
that unfolds `checksum.sum_short`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_codec

set_option autoImplicit false

namespace CodecEffect

/-- The continuation after a 40-byte prefix in `sum_short`. -/
inductive SumShortAfter40 (bytes : Slice U8) (sum : U64) : U64 → Prop
  | eq40 (exact40 : Slice.len bytes = 40#usize) :
      SumShortAfter40 bytes sum sum
  | gt40 {out : U64}
      (not40 : Slice.len bytes ≠ 40#usize)
      (rest : SumRestRun bytes sum 40#usize out) :
      SumShortAfter40 bytes sum out

/-- The continuation after a 64-byte prefix in `sum_short`. -/
inductive SumShortAfter64 (bytes : Slice U8) (sum : U64) : U64 → Prop
  | lt72 {out : U64}
      (below72 : Slice.len bytes < 72#usize)
      (tail : SumTailRun bytes sum 64#usize out) :
      SumShortAfter64 bytes sum out
  | ge72 {out : U64}
      (atLeast72 : ¬ Slice.len bytes < 72#usize)
      (rest : SumRestRun bytes sum 64#usize out) :
      SumShortAfter64 bytes sum out

/-- What a run of `checksum::sum_short` answers. -/
inductive SumShortRun (bytes : Slice U8) : U64 → Prop
  | lt40 {out : U64}
      (span64 : SpanAtRun bytes 0#usize 64#usize none)
      (span40 : SpanAtRun bytes 0#usize 40#usize none)
      (rest : SumRestRun bytes 0#u64 0#usize out) :
      SumShortRun bytes out
  | ge40 {span : Slice U8} {sum out : U64}
      (span64 : SpanAtRun bytes 0#usize 64#usize none)
      (span40 : SpanAtRun bytes 0#usize 40#usize (some span))
      (words : AddWordsRun 0#u64 span 5#usize sum)
      (after : SumShortAfter40 bytes sum out) :
      SumShortRun bytes out
  | ge64 {span : Slice U8} {sum out : U64}
      (span64 : SpanAtRun bytes 0#usize 64#usize (some span))
      (words : AddWordsRun 0#u64 span 8#usize sum)
      (after : SumShortAfter64 bytes sum out) :
      SumShortRun bytes out

theorem sum_short_to_run {bytes : Slice U8} {out : U64}
    (h : checksum.sum_short bytes = ok out) :
    SumShortRun bytes out := by
  unfold checksum.sum_short at h
  obtain ⟨o64, hs64, h1⟩ := Library.bind_ok_inv h
  have hr64 := span_at_to_run hs64
  cases o64 with
  | none =>
    obtain ⟨o40, hs40, h2⟩ := Library.bind_ok_inv h1
    have hr40 := span_at_to_run hs40
    cases o40 with
    | none =>
      have hrr := sum_rest_to_run h2
      exact .lt40 hr64 hr40 hrr
    | some span =>
      obtain ⟨sum, hw, h3⟩ := Library.bind_ok_inv h2
      have hrw := add_words_to_run hw
      by_cases heq : Slice.len bytes = 40#usize
      · simp only [heq, ↓reduceIte] at h3
        have hout := Result.ok.injEq.mp h3
        subst hout
        exact .ge40 hr64 hr40 hrw (.eq40 heq)
      · simp only [heq, ↓reduceIte] at h3
        have hrr := sum_rest_to_run h3
        exact .ge40 hr64 hr40 hrw (.gt40 heq hrr)
  | some span =>
    obtain ⟨sum, hw, h2⟩ := Library.bind_ok_inv h1
    have hrw := add_words_to_run hw
    by_cases hlt : Slice.len bytes < 72#usize
    · simp only [hlt, ↓reduceIte] at h2
      have hrt := sum_tail_to_run h2
      exact .ge64 hr64 hrw (.lt72 hlt hrt)
    · simp only [hlt, ↓reduceIte] at h2
      have hrr := sum_rest_to_run h2
      exact .ge64 hr64 hrw (.ge72 hlt hrr)

private theorem after40_eval {bytes : Slice U8} {sum out : U64}
    (h : SumShortAfter40 bytes sum out) :
    (let i := Slice.len bytes
      if i = 40#usize then ok sum else checksum.sum_rest bytes sum 40#usize) = ok out := by
  match h with
  | .eq40 (exact40 := heq) => simp only [heq, ↓reduceIte]
  | .gt40 (not40 := hne) (rest := hrest) =>
    simp only [hne, ↓reduceIte]
    exact sum_rest_of_run hrest

private theorem after64_eval {bytes : Slice U8} {sum out : U64}
    (h : SumShortAfter64 bytes sum out) :
    (let i := Slice.len bytes
      if i < 72#usize then checksum.sum_tail bytes sum 64#usize
      else checksum.sum_rest bytes sum 64#usize) = ok out := by
  match h with
  | .lt72 (below72 := hlt) (tail := htail) =>
    simp only [hlt, ↓reduceIte]
    exact sum_tail_of_run htail
  | .ge72 (atLeast72 := hge) (rest := hrest) =>
    simp only [hge, ↓reduceIte]
    exact sum_rest_of_run hrest

theorem sum_short_of_run {bytes : Slice U8} {out : U64}
    (run : SumShortRun bytes out) : checksum.sum_short bytes = ok out := by
  unfold checksum.sum_short
  match run with
  | .lt40 (span64 := h64) (span40 := h40) (rest := hrest) =>
    rw [span_at_of_run h64, bind_ok]
    dsimp only
    rw [span_at_of_run h40, bind_ok]
    dsimp only
    exact sum_rest_of_run hrest
  | .ge40 (span64 := h64) (span40 := h40) (words := hwords) (after := hafter) =>
    rw [span_at_of_run h64, bind_ok]
    dsimp only
    rw [span_at_of_run h40, bind_ok]
    dsimp only
    rw [add_words_of_run hwords, bind_ok]
    exact after40_eval hafter
  | .ge64 (span64 := h64) (words := hwords) (after := hafter) =>
    rw [span_at_of_run h64, bind_ok]
    dsimp only
    rw [add_words_of_run hwords, bind_ok]
    exact after64_eval hafter

/-- `checksum::sum_short` returns `out` if and only if a `SumShortRun` yields `out`. -/
theorem sum_short_effect (bytes : Slice U8) (out : U64) :
    checksum.sum_short bytes = ok out ↔ SumShortRun bytes out :=
  ⟨sum_short_to_run, sum_short_of_run⟩

end CodecEffect
