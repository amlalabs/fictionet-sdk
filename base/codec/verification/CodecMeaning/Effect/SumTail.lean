module

public import FictionetCodec.Groups.checksum_le_pair
public import CodecMeaning.Effect.SpanAt
public import CodecMeaning.Effect.ByteIn
public import CodecMeaning.Effect.LeQuad
public import CodecMeaning.Effect.LePair
public import CodecMeaning.Effect.AddWide
import Library
public import FictionetCodec.Groups.checksum_sum_tail
import all FictionetCodec.Groups.checksum_sum_tail

/-! # `checksum::sum_tail`, the one place proofs read it

`sum_tail` adds up to six remaining bytes starting at `at_` into `sum`, reading
an optional four-byte quad and an optional two-byte pair, then folding with
`add_wide`.

`sum_tail_effect` states every branch as `SumTailRun`. This is the only file
that unfolds `checksum.sum_tail`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_codec

set_option autoImplicit false

namespace CodecEffect

/-- The optional two-byte pair read after a four-byte quad in `sum_tail`. -/
inductive SumTailQuadPair (bytes : Slice U8) (tail : U64) (at1 : Usize) : U64 → Prop
  | none
      (span2 : SpanAtRun bytes at1 2#usize none) :
      SumTailQuadPair bytes tail at1 tail
  | some {pair : Slice U8} {b0 b1 : U8} {tail1 : U64}
      (span2 : SpanAtRun bytes at1 2#usize (some pair))
      (byte0 : ByteInRun pair 0#usize b0)
      (byte1 : ByteInRun pair 1#usize b1)
      (add : tail + lePairValue b0 b1 = ok tail1) :
      SumTailQuadPair bytes tail at1 tail1

/-- The quad-branch tail sum: decode the quad, advance `at_` by four, and add
any trailing pair. -/
inductive SumTailQuadStep (bytes : Slice U8) (quad : Slice U8) (at_ : Usize) : U64 → Prop
  | mk {tail tail1 : U64} {at1 : Usize}
      (read : LeQuadRun quad tail)
      (advance : at_ + 4#usize = ok at1)
      (pair : SumTailQuadPair bytes tail at1 tail1) :
      SumTailQuadStep bytes quad at_ tail1

/-- What a run of `checksum::sum_tail` answers. -/
inductive SumTailRun (bytes : Slice U8) (sum : U64) (at_ : Usize) : U64 → Prop
  | noneNone
      (span4 : SpanAtRun bytes at_ 4#usize none)
      (span2 : SpanAtRun bytes at_ 2#usize none) :
      SumTailRun bytes sum at_ sum
  | nonePair {pair : Slice U8} {b0 b1 : U8} {out : U64}
      (span4 : SpanAtRun bytes at_ 4#usize none)
      (span2 : SpanAtRun bytes at_ 2#usize (some pair))
      (byte0 : ByteInRun pair 0#usize b0)
      (byte1 : ByteInRun pair 1#usize b1)
      (wide : AddWideRun sum (lePairValue b0 b1) out) :
      SumTailRun bytes sum at_ out
  | quad {quad : Slice U8} {tail1 out : U64}
      (span4 : SpanAtRun bytes at_ 4#usize (some quad))
      (step : SumTailQuadStep bytes quad at_ tail1)
      (wide : AddWideRun sum tail1 out) :
      SumTailRun bytes sum at_ out

theorem sum_tail_to_run {bytes : Slice U8} {sum : U64} {at_ : Usize} {out : U64}
    (h : checksum.sum_tail bytes sum at_ = ok out) :
    SumTailRun bytes sum at_ out := by
  unfold checksum.sum_tail at h
  obtain ⟨o4, hs4, h1⟩ := Library.bind_ok_inv h
  have hrs4 := span_at_to_run hs4
  cases o4 with
  | none =>
    obtain ⟨o2, hs2, h2⟩ := Library.bind_ok_inv h1
    have hrs2 := span_at_to_run hs2
    cases o2 with
    | none =>
      have hout := Result.ok.injEq.mp h2
      subst hout
      exact .noneNone hrs4 hrs2
    | some pair =>
      obtain ⟨x, hp, h3⟩ := Library.bind_ok_inv h2
      rw [le_pair_eq] at hp
      obtain ⟨b0, hb0, hp1⟩ := Library.bind_ok_inv hp
      have hrb0 := byte_in_to_run hb0
      obtain ⟨b1, hb1, hp2⟩ := Library.bind_ok_inv hp1
      have hrb1 := byte_in_to_run hb1
      have hx := Result.ok.injEq.mp hp2
      subst hx
      have hrw := add_wide_to_run h3
      exact .nonePair hrs4 hrs2 hrb0 hrb1 hrw
  | some quad =>
    obtain ⟨tail, hq, h2⟩ := Library.bind_ok_inv h1
    have hrq := le_quad_to_run hq
    obtain ⟨at1, hinc, h3⟩ := Library.bind_ok_inv h2
    obtain ⟨o2, hs2, h4⟩ := Library.bind_ok_inv h3
    have hrs2 := span_at_to_run hs2
    obtain ⟨tail1, hpair, h5⟩ := Library.bind_ok_inv h4
    have hrw := add_wide_to_run h5
    cases o2 with
    | none =>
      have ht := Result.ok.injEq.mp hpair
      subst ht
      exact .quad hrs4 (.mk hrq hinc (.none hrs2)) hrw
    | some pair =>
      obtain ⟨x, hp, hadd⟩ := Library.bind_ok_inv hpair
      rw [le_pair_eq] at hp
      obtain ⟨b0, hb0, hp1⟩ := Library.bind_ok_inv hp
      have hrb0 := byte_in_to_run hb0
      obtain ⟨b1, hb1, hp2⟩ := Library.bind_ok_inv hp1
      have hrb1 := byte_in_to_run hb1
      have hx := Result.ok.injEq.mp hp2
      subst hx
      exact .quad hrs4 (.mk hrq hinc (.some hrs2 hrb0 hrb1 hadd)) hrw

private theorem quad_pair_eval {bytes : Slice U8} {tail tail1 : U64} {at1 : Usize}
    {α : Type} {f : U64 → Result α} (h : SumTailQuadPair bytes tail at1 tail1) :
    (do
      let o1 ← checksum.span_at bytes at1 2#usize
      let t ← match o1 with
        | none => ok tail
        | some pair => do
          let i1 ← checksum.le_pair pair
          tail + i1
      f t) = f tail1 := by
  match h with
  | .none (span2 := hspan2) =>
    rw [span_at_of_run hspan2, bind_ok]
    dsimp only
    rw [bind_ok]
  | .some (span2 := hspan2) (byte0 := hb0) (byte1 := hb1) (add := hadd) =>
    rw [span_at_of_run hspan2, bind_ok]
    dsimp only
    rw [le_pair_eq, byte_in_of_run hb0, bind_ok, byte_in_of_run hb1, bind_ok, bind_ok, hadd,
      bind_ok]

private theorem quad_step_eval {bytes quad : Slice U8} {at_ : Usize} {tail1 : U64}
    {α : Type} {f : U64 → Result α} (h : SumTailQuadStep bytes quad at_ tail1) :
    (do
      let tail ← checksum.le_quad quad
      let i ← at_ + 4#usize
      let o1 ← checksum.span_at bytes i 2#usize
      let t ← match o1 with
        | none => ok tail
        | some pair => do
          let i1 ← checksum.le_pair pair
          tail + i1
      f t) = f tail1 := by
  match h with
  | .mk (read := hquad) (advance := hinc) (pair := hpair) =>
    rw [le_quad_of_run hquad, bind_ok, hinc, bind_ok]
    exact quad_pair_eval hpair

theorem sum_tail_of_run {bytes : Slice U8} {sum : U64} {at_ : Usize} {out : U64}
    (run : SumTailRun bytes sum at_ out) : checksum.sum_tail bytes sum at_ = ok out := by
  unfold checksum.sum_tail
  match run with
  | .noneNone (span4 := hspan4) (span2 := hspan2) =>
    rw [span_at_of_run hspan4, bind_ok]
    dsimp only
    rw [span_at_of_run hspan2, bind_ok]
  | .nonePair (span4 := hspan4) (span2 := hspan2) (byte0 := hb0) (byte1 := hb1) (wide := hwide) =>
    rw [span_at_of_run hspan4, bind_ok]
    dsimp only
    rw [span_at_of_run hspan2, bind_ok]
    dsimp only
    rw [le_pair_eq, byte_in_of_run hb0, bind_ok, byte_in_of_run hb1, bind_ok, bind_ok]
    exact add_wide_of_run hwide
  | .quad (span4 := hspan4) (step := hstep) (wide := hwide) =>
    rw [span_at_of_run hspan4, bind_ok]
    dsimp only
    exact Eq.trans (quad_step_eval hstep) (add_wide_of_run hwide)

/-- `checksum::sum_tail` returns `out` if and only if a `SumTailRun` yields `out`. -/
theorem sum_tail_effect (bytes : Slice U8) (sum : U64) (at_ : Usize) (out : U64) :
    checksum.sum_tail bytes sum at_ = ok out ↔
      SumTailRun bytes sum at_ out :=
  ⟨sum_tail_to_run, sum_tail_of_run⟩

end CodecEffect
