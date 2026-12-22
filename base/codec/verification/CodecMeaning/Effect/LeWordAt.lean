module

public import FictionetCodec.Groups.checksum_span_at
public import CodecMeaning.Effect.SpanAt
public import CodecMeaning.Effect.LeWord
import Library
public import FictionetCodec.Groups.checksum_le_word_at
import all FictionetCodec.Groups.checksum_le_word_at

/-! # `checksum::le_word_at`, the one place proofs read it

`le_word_at` fetches an eight-byte slice starting at `at_` via `span_at` and
decodes it with `le_word`, or returns zero if fewer than eight bytes remain.

`le_word_at_effect` states both outcomes as `LeWordAtRun`. This is the only file
that unfolds `checksum.le_word_at`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_codec

set_option autoImplicit false

namespace CodecEffect

/-- What a run of `checksum::le_word_at` answers. -/
inductive LeWordAtRun (span : Slice U8) (at_ : Usize) : U64 → Prop
  | miss
      (slice : SpanAtRun span at_ 8#usize none) :
      LeWordAtRun span at_ 0#u64
  | hit {word : Slice U8} {out : U64}
      (slice : SpanAtRun span at_ 8#usize (some word))
      (decode : LeWordRun word out) :
      LeWordAtRun span at_ out

theorem le_word_at_to_run {span : Slice U8} {at_ : Usize} {out : U64}
    (h : checksum.le_word_at span at_ = ok out) :
    LeWordAtRun span at_ out := by
  unfold checksum.le_word_at at h
  obtain ⟨opt, hsp, hrest⟩ := Library.bind_ok_inv h
  have hrsp := span_at_to_run hsp
  cases opt with
  | none =>
    have hout := Result.ok.injEq.mp hrest
    subst hout
    exact .miss hrsp
  | some word =>
    have hrw := le_word_to_run hrest
    exact .hit hrsp hrw

theorem le_word_at_of_run {span : Slice U8} {at_ : Usize} {out : U64}
    (run : LeWordAtRun span at_ out) : checksum.le_word_at span at_ = ok out := by
  unfold checksum.le_word_at
  match run with
  | .miss (slice := hspan) =>
    rw [span_at_of_run hspan, bind_ok]
  | .hit (slice := hspan) (decode := hword) =>
    rw [span_at_of_run hspan, bind_ok]
    exact le_word_of_run hword

/-- `checksum::le_word_at` returns `out` if and only if a `LeWordAtRun` yields `out`. -/
theorem le_word_at_effect (span : Slice U8) (at_ : Usize) (out : U64) :
    checksum.le_word_at span at_ = ok out ↔
      LeWordAtRun span at_ out :=
  ⟨le_word_at_to_run, le_word_at_of_run⟩

end CodecEffect
