module

public import FictionetCodec.Groups.checksum_byte_in
import Library

/-! # `checksum::byte_in`, the one place proofs read it

`byte_in` reads the byte at `at_` in `span`, returning zero when `at_` is out
of bounds.

`byte_in_effect` states both outcomes as `ByteInRun`, carrying the one step the
call takes. This is the only file that unfolds `checksum.byte_in`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_codec

set_option autoImplicit false

namespace CodecEffect

/-- What a run of `checksum::byte_in` answers and the step it takes. -/
inductive ByteInRun (span : Slice U8) (at_ : Usize) : U8 → Nat → Prop
  | miss
      (get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8) span at_ = ok none) :
      ByteInRun span at_ 0#u8 1
  | hit {byte : U8}
      (get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8) span at_ =
        ok (some byte)) :
      ByteInRun span at_ byte 1

/-- Every run of `checksum::byte_in` produces the same byte and step count. -/
theorem ByteInRun.det {span : Slice U8} {at_ : Usize} {out1 out2 : U8} {s1 s2 : Nat}
    (r1 : ByteInRun span at_ out1 s1) (r2 : ByteInRun span at_ out2 s2) :
    out1 = out2 ∧ s1 = s2 := by
  match r1, r2 with
  | .miss (get := _), .miss (get := _) => exact ⟨rfl, rfl⟩
  | .miss (get := hg1), .hit (get := hg2) => rw [hg1, Result.ok.injEq] at hg2; cases hg2
  | .hit (get := hg1), .miss (get := hg2) => rw [hg1, Result.ok.injEq] at hg2; cases hg2
  | .hit (get := hg1), .hit (get := hg2) =>
    rw [hg1, Result.ok.injEq, Option.some.injEq] at hg2
    exact ⟨hg2, rfl⟩

theorem byte_in_to_run {span : Slice U8} {at_ : Usize} {out : U8}
    (h : checksum.byte_in span at_ = ok out) :
    ByteInRun span at_ out 1 := by
  unfold checksum.byte_in at h
  obtain ⟨opt, hget, hret⟩ := Library.bind_ok_inv h
  cases opt with
  | none =>
    have hout := Result.ok.injEq.mp hret
    subst hout
    exact .miss hget
  | some byte =>
    have hout := Result.ok.injEq.mp hret
    subst hout
    exact .hit hget

theorem byte_in_of_run {span : Slice U8} {at_ : Usize} {out : U8} {steps : Nat}
    (run : ByteInRun span at_ out steps) : checksum.byte_in span at_ = ok out := by
  unfold checksum.byte_in
  match run with
  | .miss (get := hget) => rw [hget, bind_ok]
  | .hit (get := hget) => rw [hget, bind_ok]

/-- `checksum::byte_in` returns `out` if and only if a `ByteInRun` yields `out`. -/
theorem byte_in_effect (span : Slice U8) (at_ : Usize) (out : U8) :
    checksum.byte_in span at_ = ok out ↔ ByteInRun span at_ out 1 :=
  ⟨byte_in_to_run, byte_in_of_run⟩

end CodecEffect
