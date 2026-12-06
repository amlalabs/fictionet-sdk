module

public import FictionetCodec.Groups.checksum_le_word
import Library

/-! # `checksum::le_word`, the one place proofs read it

`le_word` converts an eight-byte slice into a little-endian `U64`, returning
zero if the slice does not have length eight.

`le_word_effect` states both outcomes as `LeWordRun`, carrying the one step the
call takes. This is the only file that unfolds `checksum.le_word`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_codec

set_option autoImplicit false

namespace CodecEffect

/-- What a run of `checksum::le_word` answers and the step it takes. -/
inductive LeWordRun (word : Slice U8) : U64 → Nat → Prop
  | ok {bytes : Std.Array U8 8#usize}
      (tryFrom : core.array.TryFromArrayCopySlice.try_from 8#usize core.marker.CopyU8 word =
        ok (.Ok bytes)) :
      LeWordRun word (core.num.U64.from_le_bytes bytes) 1
  | err {e : core.array.TryFromSliceError}
      (tryFrom : core.array.TryFromArrayCopySlice.try_from 8#usize core.marker.CopyU8 word =
        ok (.Err e)) :
      LeWordRun word 0#u64 1

/-- Every run of `checksum::le_word` produces the same value and step count. -/
theorem LeWordRun.det {word : Slice U8} {out1 out2 : U64} {s1 s2 : Nat}
    (r1 : LeWordRun word out1 s1) (r2 : LeWordRun word out2 s2) :
    out1 = out2 ∧ s1 = s2 := by
  match r1, r2 with
  | .ok (tryFrom := ht1), .ok (tryFrom := ht2) =>
    rw [ht1, Result.ok.injEq, core.result.Result.Ok.injEq] at ht2
    subst ht2
    exact ⟨rfl, rfl⟩
  | .ok (tryFrom := ht1), .err (tryFrom := ht2) => rw [ht1, Result.ok.injEq] at ht2; cases ht2
  | .err (tryFrom := ht1), .ok (tryFrom := ht2) => rw [ht1, Result.ok.injEq] at ht2; cases ht2
  | .err (tryFrom := _), .err (tryFrom := _) => exact ⟨rfl, rfl⟩

theorem le_word_to_run {word : Slice U8} {out : U64}
    (h : checksum.le_word word = ok out) :
    LeWordRun word out 1 := by
  unfold checksum.le_word at h
  obtain ⟨res, htry, hret⟩ := Library.bind_ok_inv h
  cases res with
  | Ok bytes =>
    have hout := Result.ok.injEq.mp hret
    subst hout
    exact .ok htry
  | Err e =>
    have hout := Result.ok.injEq.mp hret
    subst hout
    exact .err htry

theorem le_word_of_run {word : Slice U8} {out : U64} {steps : Nat}
    (run : LeWordRun word out steps) : checksum.le_word word = ok out := by
  unfold checksum.le_word
  match run with
  | .ok (tryFrom := htry) => rw [htry, bind_ok]
  | .err (tryFrom := htry) => rw [htry, bind_ok]

/-- `checksum::le_word` returns `out` if and only if a `LeWordRun` yields `out`. -/
theorem le_word_effect (word : Slice U8) (out : U64) :
    checksum.le_word word = ok out ↔ LeWordRun word out 1 :=
  ⟨le_word_to_run, le_word_of_run⟩

end CodecEffect
