module

public import FictionetCodec.Groups.checksum_le_quad
import Library

/-! # `checksum::le_quad`, the one place proofs read it

`le_quad` converts a four-byte slice into a little-endian `U32` widened to
`U64`, returning zero if the slice does not have length four.

`le_quad_effect` states both outcomes as `LeQuadRun`, carrying the one step the
call takes. This is the only file that unfolds `checksum.le_quad`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_codec

set_option autoImplicit false

namespace CodecEffect

/-- What a run of `checksum::le_quad` answers and the step it takes. -/
inductive LeQuadRun (quad : Slice U8) : U64 → Nat → Prop
  | ok {bytes : Std.Array U8 4#usize}
      (tryFrom : core.array.TryFromArrayCopySlice.try_from 4#usize core.marker.CopyU8 quad =
        ok (.Ok bytes)) :
      LeQuadRun quad (core.convert.num.FromU64U32.from (core.num.U32.from_le_bytes bytes)) 1
  | err {e : core.array.TryFromSliceError}
      (tryFrom : core.array.TryFromArrayCopySlice.try_from 4#usize core.marker.CopyU8 quad =
        ok (.Err e)) :
      LeQuadRun quad 0#u64 1

/-- Every run of `checksum::le_quad` produces the same value and step count. -/
theorem LeQuadRun.det {quad : Slice U8} {out1 out2 : U64} {s1 s2 : Nat}
    (r1 : LeQuadRun quad out1 s1) (r2 : LeQuadRun quad out2 s2) :
    out1 = out2 ∧ s1 = s2 := by
  match r1, r2 with
  | .ok (tryFrom := ht1), .ok (tryFrom := ht2) =>
    rw [ht1, Result.ok.injEq, core.result.Result.Ok.injEq] at ht2
    subst ht2
    exact ⟨rfl, rfl⟩
  | .ok (tryFrom := ht1), .err (tryFrom := ht2) => rw [ht1, Result.ok.injEq] at ht2; cases ht2
  | .err (tryFrom := ht1), .ok (tryFrom := ht2) => rw [ht1, Result.ok.injEq] at ht2; cases ht2
  | .err (tryFrom := _), .err (tryFrom := _) => exact ⟨rfl, rfl⟩

theorem le_quad_to_run {quad : Slice U8} {out : U64}
    (h : checksum.le_quad quad = ok out) :
    LeQuadRun quad out 1 := by
  unfold checksum.le_quad at h
  obtain ⟨res, htry, hret⟩ := Library.bind_ok_inv h
  cases res with
  | Ok bytes =>
    simp only [lift, bind_ok] at hret
    have hout := Result.ok.injEq.mp hret
    subst hout
    exact .ok htry
  | Err e =>
    have hout := Result.ok.injEq.mp hret
    subst hout
    exact .err htry

theorem le_quad_of_run {quad : Slice U8} {out : U64} {steps : Nat}
    (run : LeQuadRun quad out steps) : checksum.le_quad quad = ok out := by
  unfold checksum.le_quad
  match run with
  | .ok (tryFrom := htry) => rw [htry, bind_ok]; simp only [lift, bind_ok]
  | .err (tryFrom := htry) => rw [htry, bind_ok]

/-- `checksum::le_quad` returns `out` if and only if a `LeQuadRun` yields `out`. -/
theorem le_quad_effect (quad : Slice U8) (out : U64) :
    checksum.le_quad quad = ok out ↔ LeQuadRun quad out 1 :=
  ⟨le_quad_to_run, le_quad_of_run⟩

end CodecEffect
