module

public import FictionetCodec.Groups.checksum_le_pair
public import CodecMeaning.Effect.SpanAt
public import CodecMeaning.Effect.ByteIn
public import CodecMeaning.Effect.LeQuad
public import CodecMeaning.Effect.LePair
public import CodecMeaning.Effect.AddWide
import Library

/-! # `checksum::sum_tail`, the one place proofs read it

`sum_tail` adds up to six remaining bytes starting at `at_` into `sum`, reading
an optional four-byte quad and an optional two-byte pair, then folding with
`add_wide`.

`sum_tail_effect` states every branch as `SumTailRun`, summing the call step
with the helpers run on that branch. This is the only file that unfolds
`checksum.sum_tail`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_codec

set_option autoImplicit false

namespace CodecEffect

/-- The optional two-byte pair read after a four-byte quad in `sum_tail`. -/
inductive SumTailQuadPair (bytes : Slice U8) (tail : U64) (at1 : Usize) : U64 → Nat → Prop
  | none {w2 : Nat}
      (span2 : SpanAtRun bytes at1 2#usize none w2) :
      SumTailQuadPair bytes tail at1 tail w2
  | some {pair : Slice U8} {b0 b1 : U8} {tail1 : U64} {w2 w0 w1 : Nat}
      (span2 : SpanAtRun bytes at1 2#usize (some pair) w2)
      (byte0 : ByteInRun pair 0#usize b0 w0)
      (byte1 : ByteInRun pair 1#usize b1 w1)
      (add : tail + lePairValue b0 b1 = ok tail1) :
      SumTailQuadPair bytes tail at1 tail1 (w2 + (1 + w0 + w1))

/-- Every `SumTailQuadPair` produces the same tail value and step count. -/
theorem SumTailQuadPair.det {bytes : Slice U8} {tail out1 out2 : U64} {at1 : Usize} {s1 s2 : Nat}
    (r1 : SumTailQuadPair bytes tail at1 out1 s1)
    (r2 : SumTailQuadPair bytes tail at1 out2 s2) :
    out1 = out2 ∧ s1 = s2 := by
  match r1, r2 with
  | .none (span2 := hs1), .none (span2 := hs2) =>
    obtain ⟨_, rfl⟩ := SpanAtRun.det hs1 hs2
    exact ⟨rfl, rfl⟩
  | .none (span2 := hs1), .some (span2 := hs2) .. =>
    obtain ⟨hopt, _⟩ := SpanAtRun.det hs1 hs2
    cases hopt
  | .some (span2 := hs1) .., .none (span2 := hs2) =>
    obtain ⟨hopt, _⟩ := SpanAtRun.det hs1 hs2
    cases hopt
  | .some (span2 := hs1) (byte0 := hb0a) (byte1 := hb1a) (add := ha1),
    .some (span2 := hs2) (byte0 := hb0b) (byte1 := hb1b) (add := ha2) =>
    obtain ⟨hopt, rfl⟩ := SpanAtRun.det hs1 hs2
    injection hopt with hpair
    subst hpair
    obtain ⟨rfl, rfl⟩ := ByteInRun.det hb0a hb0b
    obtain ⟨rfl, rfl⟩ := ByteInRun.det hb1a hb1b
    rw [ha1, Result.ok.injEq] at ha2
    exact ⟨ha2, rfl⟩

/-- The quad-branch tail sum: decode the quad, advance `at_` by four, and add
any trailing pair. -/
inductive SumTailQuadStep (bytes : Slice U8) (quad : Slice U8) (at_ : Usize) : U64 → Nat → Prop
  | mk {tail tail1 : U64} {at1 : Usize} {wq wp : Nat}
      (read : LeQuadRun quad tail wq)
      (advance : at_ + 4#usize = ok at1)
      (pair : SumTailQuadPair bytes tail at1 tail1 wp) :
      SumTailQuadStep bytes quad at_ tail1 (wq + wp)

/-- Every `SumTailQuadStep` produces the same tail value and step count. -/
theorem SumTailQuadStep.det {bytes quad : Slice U8} {at_ : Usize} {out1 out2 : U64} {s1 s2 : Nat}
    (r1 : SumTailQuadStep bytes quad at_ out1 s1)
    (r2 : SumTailQuadStep bytes quad at_ out2 s2) :
    out1 = out2 ∧ s1 = s2 := by
  match r1, r2 with
  | .mk (read := hq1) (advance := hi1) (pair := hp1),
    .mk (read := hq2) (advance := hi2) (pair := hp2) =>
    obtain ⟨rfl, rfl⟩ := LeQuadRun.det hq1 hq2
    rw [hi1, Result.ok.injEq] at hi2
    subst hi2
    obtain ⟨rfl, rfl⟩ := SumTailQuadPair.det hp1 hp2
    exact ⟨rfl, rfl⟩

/-- What a run of `checksum::sum_tail` answers and the steps it takes. -/
inductive SumTailRun (bytes : Slice U8) (sum : U64) (at_ : Usize) : U64 → Nat → Prop
  | noneNone {w4 w2 : Nat}
      (span4 : SpanAtRun bytes at_ 4#usize none w4)
      (span2 : SpanAtRun bytes at_ 2#usize none w2) :
      SumTailRun bytes sum at_ sum (1 + w4 + w2)
  | nonePair {pair : Slice U8} {b0 b1 : U8} {out : U64} {w4 w2 w0 w1 wa : Nat}
      (span4 : SpanAtRun bytes at_ 4#usize none w4)
      (span2 : SpanAtRun bytes at_ 2#usize (some pair) w2)
      (byte0 : ByteInRun pair 0#usize b0 w0)
      (byte1 : ByteInRun pair 1#usize b1 w1)
      (wide : AddWideRun sum (lePairValue b0 b1) out wa) :
      SumTailRun bytes sum at_ out (1 + w4 + w2 + (1 + w0 + w1) + wa)
  | quad {quad : Slice U8} {tail1 out : U64} {w4 ws wa : Nat}
      (span4 : SpanAtRun bytes at_ 4#usize (some quad) w4)
      (step : SumTailQuadStep bytes quad at_ tail1 ws)
      (wide : AddWideRun sum tail1 out wa) :
      SumTailRun bytes sum at_ out (1 + w4 + ws + wa)

/-- Every run of `checksum::sum_tail` produces the same value and step count. -/
theorem SumTailRun.det {bytes : Slice U8} {sum out1 out2 : U64} {at_ : Usize} {s1 s2 : Nat}
    (r1 : SumTailRun bytes sum at_ out1 s1) (r2 : SumTailRun bytes sum at_ out2 s2) :
    out1 = out2 ∧ s1 = s2 := by
  match r1, r2 with
  | .noneNone (span4 := hs4a) (span2 := hs2a),
    .noneNone (span4 := hs4b) (span2 := hs2b) =>
    obtain ⟨_, rfl⟩ := SpanAtRun.det hs4a hs4b
    obtain ⟨_, rfl⟩ := SpanAtRun.det hs2a hs2b
    exact ⟨rfl, rfl⟩
  | .noneNone (span2 := hs2a) .., .nonePair (span2 := hs2b) .. =>
    obtain ⟨hopt, _⟩ := SpanAtRun.det hs2a hs2b
    cases hopt
  | .noneNone (span4 := hs4a) .., .quad (span4 := hs4b) .. =>
    obtain ⟨hopt, _⟩ := SpanAtRun.det hs4a hs4b
    cases hopt
  | .nonePair (span2 := hs2a) .., .noneNone (span2 := hs2b) .. =>
    obtain ⟨hopt, _⟩ := SpanAtRun.det hs2a hs2b
    cases hopt
  | .nonePair (span4 := hs4a) (span2 := hs2a) (byte0 := hb0a) (byte1 := hb1a) (wide := hwa),
    .nonePair (span4 := hs4b) (span2 := hs2b) (byte0 := hb0b) (byte1 := hb1b) (wide := hwb) =>
    obtain ⟨_, rfl⟩ := SpanAtRun.det hs4a hs4b
    obtain ⟨hopt, rfl⟩ := SpanAtRun.det hs2a hs2b
    injection hopt with hp
    subst hp
    obtain ⟨rfl, rfl⟩ := ByteInRun.det hb0a hb0b
    obtain ⟨rfl, rfl⟩ := ByteInRun.det hb1a hb1b
    obtain ⟨rfl, rfl⟩ := AddWideRun.det hwa hwb
    exact ⟨rfl, rfl⟩
  | .nonePair (span4 := hs4a) .., .quad (span4 := hs4b) .. =>
    obtain ⟨hopt, _⟩ := SpanAtRun.det hs4a hs4b
    cases hopt
  | .quad (span4 := hs4a) .., .noneNone (span4 := hs4b) .. =>
    obtain ⟨hopt, _⟩ := SpanAtRun.det hs4a hs4b
    cases hopt
  | .quad (span4 := hs4a) .., .nonePair (span4 := hs4b) .. =>
    obtain ⟨hopt, _⟩ := SpanAtRun.det hs4a hs4b
    cases hopt
  | .quad (span4 := hs4a) (step := hsta) (wide := hwa),
    .quad (span4 := hs4b) (step := hstb) (wide := hwb) =>
    obtain ⟨hopt, rfl⟩ := SpanAtRun.det hs4a hs4b
    injection hopt with hq
    subst hq
    obtain ⟨rfl, rfl⟩ := SumTailQuadStep.det hsta hstb
    obtain ⟨rfl, rfl⟩ := AddWideRun.det hwa hwb
    exact ⟨rfl, rfl⟩

/-- Exact step count of `checksum::sum_tail` from its inputs. -/
noncomputable def sumTailSteps (bytes : Slice U8) (sum : U64) (at_ : Usize) : Nat :=
  open Classical in
  if h : ∃ out w, SumTailRun bytes sum at_ out w then
    h.choose_spec.choose
  else 0

theorem sum_tail_to_run {bytes : Slice U8} {sum : U64} {at_ : Usize} {out : U64}
    (h : checksum.sum_tail bytes sum at_ = ok out) :
    SumTailRun bytes sum at_ out (sumTailSteps bytes sum at_) := by
  have hrun : ∃ w, SumTailRun bytes sum at_ out w := by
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
        exact ⟨_, .noneNone hrs4 hrs2⟩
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
        exact ⟨_, .nonePair hrs4 hrs2 hrb0 hrb1 hrw⟩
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
        exact ⟨_, .quad hrs4 (.mk hrq hinc (.none hrs2)) hrw⟩
      | some pair =>
        obtain ⟨x, hp, hadd⟩ := Library.bind_ok_inv hpair
        rw [le_pair_eq] at hp
        obtain ⟨b0, hb0, hp1⟩ := Library.bind_ok_inv hp
        have hrb0 := byte_in_to_run hb0
        obtain ⟨b1, hb1, hp2⟩ := Library.bind_ok_inv hp1
        have hrb1 := byte_in_to_run hb1
        have hx := Result.ok.injEq.mp hp2
        subst hx
        exact ⟨_, .quad hrs4 (.mk hrq hinc (.some hrs2 hrb0 hrb1 hadd)) hrw⟩
  obtain ⟨w, run⟩ := hrun
  have hst : sumTailSteps bytes sum at_ = w := by
    unfold sumTailSteps
    have hex : ∃ o s, SumTailRun bytes sum at_ o s := ⟨out, w, run⟩
    simp only [hex, ↓reduceDIte]
    exact (SumTailRun.det hex.choose_spec.choose_spec run).2
  rwa [hst]

private theorem quad_pair_eval {bytes : Slice U8} {tail tail1 : U64} {at1 : Usize} {steps : Nat}
    {α : Type} {f : U64 → Result α} (h : SumTailQuadPair bytes tail at1 tail1 steps) :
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

private theorem quad_step_eval {bytes quad : Slice U8} {at_ : Usize} {tail1 : U64} {steps : Nat}
    {α : Type} {f : U64 → Result α} (h : SumTailQuadStep bytes quad at_ tail1 steps) :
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

theorem sum_tail_of_run {bytes : Slice U8} {sum : U64} {at_ : Usize} {out : U64} {steps : Nat}
    (run : SumTailRun bytes sum at_ out steps) : checksum.sum_tail bytes sum at_ = ok out := by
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
      SumTailRun bytes sum at_ out (sumTailSteps bytes sum at_) :=
  ⟨sum_tail_to_run, sum_tail_of_run⟩

end CodecEffect
