module

public import FictionetCodec.Groups.checksum_le_pair
public import CodecMeaning.Effect.SpanAt
public import CodecMeaning.Effect.AddWords
public import CodecMeaning.Effect.SumTail
import Library
public import FictionetCodec.Groups.checksum_sum_rest
public import FictionetCodec.Groups.checksum_sum_tail
import all FictionetCodec.Groups.checksum_sum_rest

/-! # `checksum::sum_rest`, the one place proofs read it

`sum_rest` adds fewer than 64 remaining bytes starting at `at_` into `sum` by
trying 32-, 16-, and 8-byte blocks with `span_at` and `add_words`, then
finishing the final fewer than 8 bytes with `sum_tail`.

`sum_rest_effect` states its run as `SumRestRun`. This is the only file that
unfolds `checksum.sum_rest`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_codec

set_option autoImplicit false

namespace CodecEffect

/-- One optional `n`-byte (`k`-word) block step in `sum_rest`. -/
inductive SumRestBlock (bytes : Slice U8) (n k : Usize) (sum : U64) (at_ : Usize) :
    (U64 × Usize) → Prop
  | skip
      (slice : SpanAtRun bytes at_ n none) :
      SumRestBlock bytes n k sum at_ (sum, at_)
  | take {span : Slice U8} {sum1 : U64} {at1 : Usize}
      (slice : SpanAtRun bytes at_ n (some span))
      (words : AddWordsRun sum span k sum1)
      (advance : at_ + n = ok at1) :
      SumRestBlock bytes n k sum at_ (sum1, at1)

/-- What a run of `checksum::sum_rest` answers. -/
inductive SumRestRun (bytes : Slice U8) (sum : U64) (at_ : Usize) : U64 → Prop
  | mk {sum1 sum2 sum3 out : U64} {at1 at2 at3 : Usize}
      (block32 : SumRestBlock bytes 32#usize 4#usize sum at_ (sum1, at1))
      (block16 : SumRestBlock bytes 16#usize 2#usize sum1 at1 (sum2, at2))
      (block8 : SumRestBlock bytes 8#usize 1#usize sum2 at2 (sum3, at3))
      (tail : SumTailRun bytes sum3 at3 out) :
      SumRestRun bytes sum at_ out

private theorem block_mp {bytes : Slice U8} {n k : Usize} {sum : U64} {at_ : Usize}
    {out : U64 × Usize}
    (h : (do
      let o ← checksum.span_at bytes at_ n
      match o with
      | none => ok (sum, at_)
      | some span => do
        let sum2 ← checksum.add_words sum span k
        let at2 ← at_ + n
        ok (sum2, at2)) = ok out) :
    SumRestBlock bytes n k sum at_ out := by
  obtain ⟨opt, hsp, hrest⟩ := Library.bind_ok_inv h
  have hrsp := span_at_to_run hsp
  cases opt with
  | none =>
    have hout := Result.ok.injEq.mp hrest
    subst hout
    exact .skip hrsp
  | some span =>
    obtain ⟨sum2, hw, h1⟩ := Library.bind_ok_inv hrest
    have hrw := add_words_to_run hw
    obtain ⟨at2, hadd, h2⟩ := Library.bind_ok_inv h1
    have hout := Result.ok.injEq.mp h2
    subst hout
    exact .take hrsp hrw hadd

private theorem block_step_mpr {bytes : Slice U8} {n k : Usize} {sum sum1 : U64}
    {at_ at1 : Usize} {α : Type} {f : U64 → Usize → Result α}
    (h : SumRestBlock bytes n k sum at_ (sum1, at1)) :
    (do
      let o ← checksum.span_at bytes at_ n
      let (s, a) ← match o with
        | none => ok (sum, at_)
        | some span => do
          let sum2 ← checksum.add_words sum span k
          let at2 ← at_ + n
          ok (sum2, at2)
      f s a) = f sum1 at1 := by
  match h with
  | .skip (slice := hspan) =>
    rw [span_at_of_run hspan, bind_ok]
    dsimp only
    rw [bind_ok]
    simp only [uncurry_apply_pair]
  | .take (slice := hspan) (words := hwords) (advance := hadd) =>
    rw [span_at_of_run hspan, bind_ok]
    dsimp only
    rw [add_words_of_run hwords, bind_ok, hadd, bind_ok, bind_ok]
    simp only [uncurry_apply_pair]

theorem sum_rest_to_run {bytes : Slice U8} {sum : U64} {at_ : Usize} {out : U64}
    (h : checksum.sum_rest bytes sum at_ = ok out) :
    SumRestRun bytes sum at_ out := by
  unfold checksum.sum_rest at h
  obtain ⟨o1, hs1, h1⟩ := Library.bind_ok_inv h
  obtain ⟨⟨sum1, at1⟩, hb1, h2⟩ := Library.bind_ok_inv h1
  simp only [uncurry_apply_pair] at h2
  have hr32 := block_mp (by rw [hs1, bind_ok]; exact hb1)
  obtain ⟨o2, hs2, h3⟩ := Library.bind_ok_inv h2
  obtain ⟨⟨sum2, at2⟩, hb2, h4⟩ := Library.bind_ok_inv h3
  simp only [uncurry_apply_pair] at h4
  have hr16 := block_mp (by rw [hs2, bind_ok]; exact hb2)
  obtain ⟨o3, hs3, h5⟩ := Library.bind_ok_inv h4
  obtain ⟨⟨sum3, at3⟩, hb3, h6⟩ := Library.bind_ok_inv h5
  simp only [uncurry_apply_pair] at h6
  have hr8 := block_mp (by rw [hs3, bind_ok]; exact hb3)
  have hrt := sum_tail_to_run h6
  exact .mk hr32 hr16 hr8 hrt

theorem sum_rest_of_run {bytes : Slice U8} {sum : U64} {at_ : Usize} {out : U64}
    (run : SumRestRun bytes sum at_ out) : checksum.sum_rest bytes sum at_ = ok out := by
  unfold checksum.sum_rest
  match run with
  | .mk (block32 := h32) (block16 := h16) (block8 := h8) (tail := htail) =>
    exact Eq.trans (block_step_mpr h32)
      (Eq.trans (block_step_mpr h16)
        (Eq.trans (block_step_mpr h8) (sum_tail_of_run htail)))

/-- `checksum::sum_rest` returns `out` if and only if a `SumRestRun` yields `out`. -/
theorem sum_rest_effect (bytes : Slice U8) (sum : U64) (at_ : Usize) (out : U64) :
    checksum.sum_rest bytes sum at_ = ok out ↔
      SumRestRun bytes sum at_ out :=
  ⟨sum_rest_to_run, sum_rest_of_run⟩

end CodecEffect
