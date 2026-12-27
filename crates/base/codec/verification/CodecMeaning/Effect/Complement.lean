module

public import FictionetCodec.Groups.checksum_complement
public import CodecMeaning.Effect.AddWide
public import CodecMeaning.Effect.FoldTo16
public import CodecMeaning.Effect.Swapped
import Library
import all FictionetCodec.Groups.checksum_complement

/-! # `checksum::complement`, the one place proofs read it

`complement` adds any trailing odd byte of `bytes` into `total` with `add_wide`,
folds to 16 bits with `fold_to_16`, swaps the two bytes with `swapped`, and
returns the bitwise complement.

`complement_effect` states its run as `ComplementRun`. This is the only file
that unfolds `checksum.complement`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_codec

set_option autoImplicit false

namespace CodecEffect

/-- Reading the optional trailing odd byte of `bytes` at `len - (len % 2)`. -/
inductive ComplementOddByte (bytes : Slice U8) : Option U8 → Prop
  | mk {rem idx : Usize} {opt : Option U8}
      (mod2 : Slice.len bytes % 2#usize = ok rem)
      (sub : Slice.len bytes - rem = ok idx)
      (get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8) bytes idx = ok opt) :
      ComplementOddByte bytes opt

/-- Incorporating the optional odd byte into `total`. -/
inductive ComplementOddAdd (total : U64) : Option U8 → U64 → Prop
  | none : ComplementOddAdd total none total
  | some {byte : U8} {total1 : U64}
      (wide : AddWideRun total (core.convert.num.FromU64U8.from byte) total1) :
      ComplementOddAdd total (some byte) total1

/-- What a run of `checksum::complement` answers. -/
inductive ComplementRun (bytes : Slice U8) (total : U64) : U16 → Prop
  | mk {opt : Option U8} {total1 : U64}
      (oddByte : ComplementOddByte bytes opt)
      (oddAdd : ComplementOddAdd total opt total1) :
      ComplementRun bytes total
        (~~~ (core.num.U16.rotate_left (foldTo16Value total1) 8#u32))

theorem complement_to_run {bytes : Slice U8} {total : U64} {out : U16}
    (h : checksum.complement bytes total = ok out) :
    ComplementRun bytes total out := by
  unfold checksum.complement at h
  obtain ⟨rem, hmod, h1⟩ := Library.bind_ok_inv h
  obtain ⟨idx, hsub, h2⟩ := Library.bind_ok_inv h1
  obtain ⟨opt, hget, h3⟩ := Library.bind_ok_inv h2
  obtain ⟨total1, hodd, h4⟩ := Library.bind_ok_inv h3
  rw [fold_to_16_eq, bind_ok, swapped_eq, bind_ok] at h4
  have hout := Result.ok.injEq.mp h4
  subst hout
  cases opt with
  | none =>
    have ht := Result.ok.injEq.mp hodd
    subst ht
    exact .mk (.mk hmod hsub hget) .none
  | some byte =>
    simp only [lift, bind_ok] at hodd
    have hrw := add_wide_to_run hodd
    exact .mk (.mk hmod hsub hget) (.some hrw)

private theorem odd_byte_eval {bytes : Slice U8} {opt : Option U8} {α : Type}
    {f : Option U8 → Result α} (h : ComplementOddByte bytes opt) :
    (do
      let i := Slice.len bytes
      let i1 := Slice.len bytes
      let i2 ← i1 % 2#usize
      let i3 ← i - i2
      let o ← core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8) bytes i3
      f o) = f opt := by
  match h with
  | .mk (mod2 := hmod) (sub := hsub) (get := hget) =>
    dsimp only
    rw [hmod, bind_ok, hsub, bind_ok, hget, bind_ok]

private theorem odd_add_eval {total total1 : U64} {opt : Option U8}
    {α : Type} {f : U64 → Result α} (h : ComplementOddAdd total opt total1) :
    (do
      let t1 ← match opt with
        | none => ok total
        | some byte => do
          let i4 ← lift (core.convert.num.FromU64U8.from byte)
          checksum.add_wide total i4
      f t1) = f total1 := by
  match h with
  | .none =>
    dsimp only
    rw [bind_ok]
  | .some (wide := hwide) =>
    dsimp only
    simp only [lift, bind_ok]
    rw [add_wide_of_run hwide, bind_ok]

theorem complement_of_run {bytes : Slice U8} {total : U64} {out : U16}
    (run : ComplementRun bytes total out) : checksum.complement bytes total = ok out := by
  unfold checksum.complement
  match run with
  | .mk (oddByte := hoddByte) (oddAdd := hoddAdd) =>
    refine Eq.trans (odd_byte_eval hoddByte) (Eq.trans (odd_add_eval hoddAdd) ?_)
    rw [fold_to_16_eq, bind_ok, swapped_eq, bind_ok]

/-- `checksum::complement` returns `out` if and only if a `ComplementRun` yields `out`. -/
theorem complement_effect (bytes : Slice U8) (total : U64) (out : U16) :
    checksum.complement bytes total = ok out ↔
      ComplementRun bytes total out :=
  ⟨complement_to_run, complement_of_run⟩

end CodecEffect
