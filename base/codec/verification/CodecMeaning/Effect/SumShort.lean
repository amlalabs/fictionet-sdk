module

public import FictionetCodec.Groups.checksum_le_pair
public import CodecMeaning.Effect.SpanAt
public import CodecMeaning.Effect.AddWords
public import CodecMeaning.Effect.SumTail
public import CodecMeaning.Effect.SumRest
import Library

/-! # `checksum::sum_short`, the one place proofs read it

`sum_short` sums a slice shorter than 128 bytes: if at least 64 bytes are
present it adds 64 bytes with `add_words` and finishes via `sum_tail` or
`sum_rest`; otherwise it tries a 40-byte prefix (returning directly at length
40, or finishing with `sum_rest`), or falls through to `sum_rest` from zero.

`sum_short_effect` states every branch as `SumShortRun`, summing the call step
with the helpers run on that branch. This is the only file that unfolds
`checksum.sum_short`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_codec

set_option autoImplicit false

namespace CodecEffect

/-- The continuation after a 40-byte prefix in `sum_short`. -/
inductive SumShortAfter40 (bytes : Slice U8) (sum : U64) : U64 → Nat → Prop
  | eq40 (exact40 : Slice.len bytes = 40#usize) :
      SumShortAfter40 bytes sum sum 0
  | gt40 {out : U64} {wr : Nat}
      (not40 : Slice.len bytes ≠ 40#usize)
      (rest : SumRestRun bytes sum 40#usize out wr) :
      SumShortAfter40 bytes sum out wr

/-- Every `SumShortAfter40` produces the same value and step count. -/
theorem SumShortAfter40.det {bytes : Slice U8} {sum out1 out2 : U64} {s1 s2 : Nat}
    (r1 : SumShortAfter40 bytes sum out1 s1) (r2 : SumShortAfter40 bytes sum out2 s2) :
    out1 = out2 ∧ s1 = s2 := by
  match r1, r2 with
  | .eq40 (exact40 := _), .eq40 (exact40 := _) => exact ⟨rfl, rfl⟩
  | .eq40 (exact40 := heq1), .gt40 (not40 := hne2) .. => exact absurd heq1 hne2
  | .gt40 (not40 := hne1) .., .eq40 (exact40 := heq2) => exact absurd heq2 hne1
  | .gt40 (rest := hr1) .., .gt40 (rest := hr2) .. => exact SumRestRun.det hr1 hr2

/-- The continuation after a 64-byte prefix in `sum_short`. -/
inductive SumShortAfter64 (bytes : Slice U8) (sum : U64) : U64 → Nat → Prop
  | lt72 {out : U64} {wt : Nat}
      (below72 : Slice.len bytes < 72#usize)
      (tail : SumTailRun bytes sum 64#usize out wt) :
      SumShortAfter64 bytes sum out wt
  | ge72 {out : U64} {wr : Nat}
      (atLeast72 : ¬ Slice.len bytes < 72#usize)
      (rest : SumRestRun bytes sum 64#usize out wr) :
      SumShortAfter64 bytes sum out wr

/-- Every `SumShortAfter64` produces the same value and step count. -/
theorem SumShortAfter64.det {bytes : Slice U8} {sum out1 out2 : U64} {s1 s2 : Nat}
    (r1 : SumShortAfter64 bytes sum out1 s1) (r2 : SumShortAfter64 bytes sum out2 s2) :
    out1 = out2 ∧ s1 = s2 := by
  match r1, r2 with
  | .lt72 (tail := ht1) .., .lt72 (tail := ht2) .. => exact SumTailRun.det ht1 ht2
  | .lt72 (below72 := hlt1) .., .ge72 (atLeast72 := hge2) .. => exact absurd hlt1 hge2
  | .ge72 (atLeast72 := hge1) .., .lt72 (below72 := hlt2) .. => exact absurd hlt2 hge1
  | .ge72 (rest := hr1) .., .ge72 (rest := hr2) .. => exact SumRestRun.det hr1 hr2

/-- What a run of `checksum::sum_short` answers and the steps it takes. -/
inductive SumShortRun (bytes : Slice U8) : U64 → Nat → Prop
  | lt40 {out : U64} {w64 w40 wr : Nat}
      (span64 : SpanAtRun bytes 0#usize 64#usize none w64)
      (span40 : SpanAtRun bytes 0#usize 40#usize none w40)
      (rest : SumRestRun bytes 0#u64 0#usize out wr) :
      SumShortRun bytes out (1 + w64 + w40 + wr)
  | ge40 {span : Slice U8} {sum out : U64} {w64 w40 ww wa : Nat}
      (span64 : SpanAtRun bytes 0#usize 64#usize none w64)
      (span40 : SpanAtRun bytes 0#usize 40#usize (some span) w40)
      (words : AddWordsRun 0#u64 span 5#usize sum ww)
      (after : SumShortAfter40 bytes sum out wa) :
      SumShortRun bytes out (1 + w64 + w40 + ww + wa)
  | ge64 {span : Slice U8} {sum out : U64} {w64 ww wa : Nat}
      (span64 : SpanAtRun bytes 0#usize 64#usize (some span) w64)
      (words : AddWordsRun 0#u64 span 8#usize sum ww)
      (after : SumShortAfter64 bytes sum out wa) :
      SumShortRun bytes out (1 + w64 + ww + wa)

/-- Every run of `checksum::sum_short` produces the same value and step count. -/
theorem SumShortRun.det {bytes : Slice U8} {out1 out2 : U64} {s1 s2 : Nat}
    (r1 : SumShortRun bytes out1 s1) (r2 : SumShortRun bytes out2 s2) :
    out1 = out2 ∧ s1 = s2 := by
  match r1, r2 with
  | .lt40 (span64 := h64a) (span40 := h40a) (rest := hra),
    .lt40 (span64 := h64b) (span40 := h40b) (rest := hrb) =>
    obtain ⟨_, rfl⟩ := SpanAtRun.det h64a h64b
    obtain ⟨_, rfl⟩ := SpanAtRun.det h40a h40b
    obtain ⟨rfl, rfl⟩ := SumRestRun.det hra hrb
    exact ⟨rfl, rfl⟩
  | .lt40 (span40 := h40a) .., .ge40 (span40 := h40b) .. =>
    obtain ⟨hopt, _⟩ := SpanAtRun.det h40a h40b
    cases hopt
  | .lt40 (span64 := h64a) .., .ge64 (span64 := h64b) .. =>
    obtain ⟨hopt, _⟩ := SpanAtRun.det h64a h64b
    cases hopt
  | .ge40 (span40 := h40a) .., .lt40 (span40 := h40b) .. =>
    obtain ⟨hopt, _⟩ := SpanAtRun.det h40a h40b
    cases hopt
  | .ge40 (span64 := h64a) (span40 := h40a) (words := hwa) (after := haa),
    .ge40 (span64 := h64b) (span40 := h40b) (words := hwb) (after := hab) =>
    obtain ⟨_, rfl⟩ := SpanAtRun.det h64a h64b
    obtain ⟨hopt, rfl⟩ := SpanAtRun.det h40a h40b
    injection hopt with hsp
    subst hsp
    obtain ⟨rfl, rfl⟩ := AddWordsRun.det hwa hwb
    obtain ⟨rfl, rfl⟩ := SumShortAfter40.det haa hab
    exact ⟨rfl, rfl⟩
  | .ge40 (span64 := h64a) .., .ge64 (span64 := h64b) .. =>
    obtain ⟨hopt, _⟩ := SpanAtRun.det h64a h64b
    cases hopt
  | .ge64 (span64 := h64a) .., .lt40 (span64 := h64b) .. =>
    obtain ⟨hopt, _⟩ := SpanAtRun.det h64a h64b
    cases hopt
  | .ge64 (span64 := h64a) .., .ge40 (span64 := h64b) .. =>
    obtain ⟨hopt, _⟩ := SpanAtRun.det h64a h64b
    cases hopt
  | .ge64 (span64 := h64a) (words := hwa) (after := haa),
    .ge64 (span64 := h64b) (words := hwb) (after := hab) =>
    obtain ⟨hopt, rfl⟩ := SpanAtRun.det h64a h64b
    injection hopt with hsp
    subst hsp
    obtain ⟨rfl, rfl⟩ := AddWordsRun.det hwa hwb
    obtain ⟨rfl, rfl⟩ := SumShortAfter64.det haa hab
    exact ⟨rfl, rfl⟩

/-- Exact step count of `checksum::sum_short` from its input. -/
noncomputable def sumShortSteps (bytes : Slice U8) : Nat :=
  open Classical in
  if h : ∃ out w, SumShortRun bytes out w then
    h.choose_spec.choose
  else 0

theorem sum_short_to_run {bytes : Slice U8} {out : U64}
    (h : checksum.sum_short bytes = ok out) :
    SumShortRun bytes out (sumShortSteps bytes) := by
  have hrun : ∃ w, SumShortRun bytes out w := by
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
        exact ⟨_, .lt40 hr64 hr40 hrr⟩
      | some span =>
        obtain ⟨sum, hw, h3⟩ := Library.bind_ok_inv h2
        have hrw := add_words_to_run hw
        by_cases heq : Slice.len bytes = 40#usize
        · simp only [heq, ↓reduceIte] at h3
          have hout := Result.ok.injEq.mp h3
          subst hout
          exact ⟨_, .ge40 hr64 hr40 hrw (.eq40 heq)⟩
        · simp only [heq, ↓reduceIte] at h3
          have hrr := sum_rest_to_run h3
          exact ⟨_, .ge40 hr64 hr40 hrw (.gt40 heq hrr)⟩
    | some span =>
      obtain ⟨sum, hw, h2⟩ := Library.bind_ok_inv h1
      have hrw := add_words_to_run hw
      by_cases hlt : Slice.len bytes < 72#usize
      · simp only [hlt, ↓reduceIte] at h2
        have hrt := sum_tail_to_run h2
        exact ⟨_, .ge64 hr64 hrw (.lt72 hlt hrt)⟩
      · simp only [hlt, ↓reduceIte] at h2
        have hrr := sum_rest_to_run h2
        exact ⟨_, .ge64 hr64 hrw (.ge72 hlt hrr)⟩
  obtain ⟨w, run⟩ := hrun
  have hst : sumShortSteps bytes = w := by
    unfold sumShortSteps
    have hex : ∃ o s, SumShortRun bytes o s := ⟨out, w, run⟩
    simp only [hex, ↓reduceDIte]
    exact (SumShortRun.det hex.choose_spec.choose_spec run).2
  rwa [hst]

private theorem after40_eval {bytes : Slice U8} {sum out : U64} {steps : Nat}
    (h : SumShortAfter40 bytes sum out steps) :
    (let i := Slice.len bytes
      if i = 40#usize then ok sum else checksum.sum_rest bytes sum 40#usize) = ok out := by
  match h with
  | .eq40 (exact40 := heq) => simp only [heq, ↓reduceIte]
  | .gt40 (not40 := hne) (rest := hrest) =>
    simp only [hne, ↓reduceIte]
    exact sum_rest_of_run hrest

private theorem after64_eval {bytes : Slice U8} {sum out : U64} {steps : Nat}
    (h : SumShortAfter64 bytes sum out steps) :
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

theorem sum_short_of_run {bytes : Slice U8} {out : U64} {steps : Nat}
    (run : SumShortRun bytes out steps) : checksum.sum_short bytes = ok out := by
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
    checksum.sum_short bytes = ok out ↔ SumShortRun bytes out (sumShortSteps bytes) :=
  ⟨sum_short_to_run, sum_short_of_run⟩

end CodecEffect
