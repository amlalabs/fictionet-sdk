module

public import FictionetCodec.Groups.checksum_span_at
public import CodecMeaning.Effect.SpanAt
public import CodecMeaning.Effect.LeWord
import Library

/-! # `checksum::le_word_at`, the one place proofs read it

`le_word_at` fetches an eight-byte slice starting at `at_` via `span_at` and
decodes it with `le_word`, or returns zero if fewer than eight bytes remain.

`le_word_at_effect` states both outcomes as `LeWordAtRun`, summing the call
step with the calls made on that branch. This is the only file that unfolds
`checksum.le_word_at`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_codec

set_option autoImplicit false

namespace CodecEffect

/-- What a run of `checksum::le_word_at` answers and the steps it takes. -/
inductive LeWordAtRun (span : Slice U8) (at_ : Usize) : U64 → Nat → Prop
  | miss {ws : Nat}
      (slice : SpanAtRun span at_ 8#usize none ws) :
      LeWordAtRun span at_ 0#u64 (1 + ws)
  | hit {word : Slice U8} {out : U64} {ws ww : Nat}
      (slice : SpanAtRun span at_ 8#usize (some word) ws)
      (decode : LeWordRun word out ww) :
      LeWordAtRun span at_ out (1 + ws + ww)

/-- Every run of `checksum::le_word_at` produces the same value and step count. -/
theorem LeWordAtRun.det {span : Slice U8} {at_ : Usize} {out1 out2 : U64} {s1 s2 : Nat}
    (r1 : LeWordAtRun span at_ out1 s1) (r2 : LeWordAtRun span at_ out2 s2) :
    out1 = out2 ∧ s1 = s2 := by
  match r1, r2 with
  | .miss (slice := hs1), .miss (slice := hs2) =>
    obtain ⟨_, rfl⟩ := SpanAtRun.det hs1 hs2
    exact ⟨rfl, rfl⟩
  | .miss (slice := hs1), .hit (slice := hs2) .. =>
    obtain ⟨hopt, _⟩ := SpanAtRun.det hs1 hs2
    cases hopt
  | .hit (slice := hs1) .., .miss (slice := hs2) =>
    obtain ⟨hopt, _⟩ := SpanAtRun.det hs1 hs2
    cases hopt
  | .hit (slice := hs1) (decode := hw1), .hit (slice := hs2) (decode := hw2) =>
    obtain ⟨hopt, rfl⟩ := SpanAtRun.det hs1 hs2
    injection hopt with hword
    subst hword
    obtain ⟨rfl, rfl⟩ := LeWordRun.det hw1 hw2
    exact ⟨rfl, rfl⟩

/-- Exact step count of `checksum::le_word_at` from its inputs. -/
noncomputable def leWordAtSteps (span : Slice U8) (at_ : Usize) : Nat :=
  open Classical in
  if h : ∃ out w, LeWordAtRun span at_ out w then
    h.choose_spec.choose
  else 0

theorem le_word_at_to_run {span : Slice U8} {at_ : Usize} {out : U64}
    (h : checksum.le_word_at span at_ = ok out) :
    LeWordAtRun span at_ out (leWordAtSteps span at_) := by
  have hrun : ∃ w, LeWordAtRun span at_ out w := by
    unfold checksum.le_word_at at h
    obtain ⟨opt, hsp, hrest⟩ := Library.bind_ok_inv h
    have hrsp := span_at_to_run hsp
    cases opt with
    | none =>
      have hout := Result.ok.injEq.mp hrest
      subst hout
      exact ⟨_, .miss hrsp⟩
    | some word =>
      have hrw := le_word_to_run hrest
      exact ⟨_, .hit hrsp hrw⟩
  obtain ⟨w, run⟩ := hrun
  have hst : leWordAtSteps span at_ = w := by
    unfold leWordAtSteps
    have hex : ∃ o s, LeWordAtRun span at_ o s := ⟨out, w, run⟩
    simp only [hex, ↓reduceDIte]
    exact (LeWordAtRun.det hex.choose_spec.choose_spec run).2
  rwa [hst]

theorem le_word_at_of_run {span : Slice U8} {at_ : Usize} {out : U64} {steps : Nat}
    (run : LeWordAtRun span at_ out steps) : checksum.le_word_at span at_ = ok out := by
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
      LeWordAtRun span at_ out (leWordAtSteps span at_) :=
  ⟨le_word_at_to_run, le_word_at_of_run⟩

end CodecEffect
