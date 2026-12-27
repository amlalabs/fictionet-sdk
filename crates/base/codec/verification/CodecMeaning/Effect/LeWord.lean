module

public import FictionetCodec.Groups.checksum_le_word
import Library
import all FictionetCodec.Groups.checksum_le_word

/-! # `checksum::le_word`, the one place proofs read it

`le_word` converts an eight-byte slice into a little-endian `U64`, returning
zero if the slice does not have length eight.

`le_word_effect` states both outcomes as `LeWordRun`. This is the only file that
unfolds `checksum.le_word`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_codec

set_option autoImplicit false

namespace CodecEffect

/-- What a run of `checksum::le_word` answers. -/
inductive LeWordRun (word : Slice U8) : U64 → Prop
  | ok {bytes : Std.Array U8 8#usize}
      (tryFrom : core.array.TryFromArrayCopySlice.try_from 8#usize core.marker.CopyU8 word =
        ok (.Ok bytes)) :
      LeWordRun word (core.num.U64.from_le_bytes bytes)
  | err {e : core.array.TryFromSliceError}
      (tryFrom : core.array.TryFromArrayCopySlice.try_from 8#usize core.marker.CopyU8 word =
        ok (.Err e)) :
      LeWordRun word 0#u64

theorem le_word_to_run {word : Slice U8} {out : U64}
    (h : checksum.le_word word = ok out) :
    LeWordRun word out := by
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

theorem le_word_of_run {word : Slice U8} {out : U64}
    (run : LeWordRun word out) : checksum.le_word word = ok out := by
  unfold checksum.le_word
  match run with
  | .ok (tryFrom := htry) => rw [htry, bind_ok]
  | .err (tryFrom := htry) => rw [htry, bind_ok]

/-- `checksum::le_word` returns `out` if and only if a `LeWordRun` yields `out`. -/
theorem le_word_effect (word : Slice U8) (out : U64) :
    checksum.le_word word = ok out ↔ LeWordRun word out :=
  ⟨le_word_to_run, le_word_of_run⟩

end CodecEffect
