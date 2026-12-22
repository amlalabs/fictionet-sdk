module

public import FictionetCodec.Groups.checksum_le_quad
import Library
import all FictionetCodec.Groups.checksum_le_quad

/-! # `checksum::le_quad`, the one place proofs read it

`le_quad` converts a four-byte slice into a little-endian `U32` widened to
`U64`, returning zero if the slice does not have length four.

`le_quad_effect` states both outcomes as `LeQuadRun`. This is the only file that
unfolds `checksum.le_quad`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_codec

set_option autoImplicit false

namespace CodecEffect

/-- What a run of `checksum::le_quad` answers. -/
inductive LeQuadRun (quad : Slice U8) : U64 → Prop
  | ok {bytes : Std.Array U8 4#usize}
      (tryFrom : core.array.TryFromArrayCopySlice.try_from 4#usize core.marker.CopyU8 quad =
        ok (.Ok bytes)) :
      LeQuadRun quad (core.convert.num.FromU64U32.from (core.num.U32.from_le_bytes bytes))
  | err {e : core.array.TryFromSliceError}
      (tryFrom : core.array.TryFromArrayCopySlice.try_from 4#usize core.marker.CopyU8 quad =
        ok (.Err e)) :
      LeQuadRun quad 0#u64

theorem le_quad_to_run {quad : Slice U8} {out : U64}
    (h : checksum.le_quad quad = ok out) :
    LeQuadRun quad out := by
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

theorem le_quad_of_run {quad : Slice U8} {out : U64}
    (run : LeQuadRun quad out) : checksum.le_quad quad = ok out := by
  unfold checksum.le_quad
  match run with
  | .ok (tryFrom := htry) => rw [htry, bind_ok]; simp only [lift, bind_ok]
  | .err (tryFrom := htry) => rw [htry, bind_ok]

/-- `checksum::le_quad` returns `out` if and only if a `LeQuadRun` yields `out`. -/
theorem le_quad_effect (quad : Slice U8) (out : U64) :
    checksum.le_quad quad = ok out ↔ LeQuadRun quad out :=
  ⟨le_quad_to_run, le_quad_of_run⟩

end CodecEffect
