module

public import FictionetCodec.Groups.checksum_complement
public import CodecMeaning.Effect.SumShort
public import CodecMeaning.Effect.TotalBlocks
public import CodecMeaning.Effect.Complement
public import CodecMeaning.Effect.InternetLong
import Library
public import FictionetCodec.Groups.checksum_internet
public import FictionetCodec.Groups.checksum_internet_long
import all FictionetCodec.Groups.checksum_internet

/-! # `checksum::internet`, the one place proofs read it

`internet` computes the RFC 1071 Internet checksum of `bytes`: slices shorter
than `SHORT_BYTES` take `sum_short` followed by `complement`; longer slices
take `internet_long`.

`internet_effect` states both branches as `InternetRun`. This is the only file
that unfolds `checksum.internet`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_codec

set_option autoImplicit false

namespace CodecEffect

/-- What a run of `checksum::internet` answers. -/
inductive InternetRun (bytes : Slice U8) : U16 → Prop
  | short {total : U64} {out : U16}
      (belowShort : Slice.len bytes < checksum.SHORT_BYTES)
      (sum : SumShortRun bytes total)
      (comp : ComplementRun bytes total out) :
      InternetRun bytes out
  | long {total : U64} {out : U16}
      (atLeastShort : ¬ Slice.len bytes < checksum.SHORT_BYTES)
      (blocks : TotalBlocksRun bytes total)
      (comp : ComplementRun bytes total out) :
      InternetRun bytes out

theorem internet_to_run {bytes : Slice U8} {out : U16}
    (h : checksum.internet bytes = ok out) :
    InternetRun bytes out := by
  unfold checksum.internet at h
  by_cases hlt : Slice.len bytes < checksum.SHORT_BYTES
  · simp only [hlt, ↓reduceIte] at h
    obtain ⟨total, hs, hcomp⟩ := Library.bind_ok_inv h
    have hrs := sum_short_to_run hs
    have hrc := complement_to_run hcomp
    exact .short hlt hrs hrc
  · simp only [hlt, ↓reduceIte] at h
    rw [internet_long_eq] at h
    obtain ⟨total, hb, hcomp⟩ := Library.bind_ok_inv h
    have hrb := total_blocks_to_run hb
    have hrc := complement_to_run hcomp
    exact .long hlt hrb hrc

theorem internet_of_run {bytes : Slice U8} {out : U16}
    (run : InternetRun bytes out) : checksum.internet bytes = ok out := by
  unfold checksum.internet
  match run with
  | .short (belowShort := hlt) (sum := hshort) (comp := hcomp) =>
    simp only [hlt, ↓reduceIte]
    rw [sum_short_of_run hshort, bind_ok]
    exact complement_of_run hcomp
  | .long (atLeastShort := hge) (blocks := hblocks) (comp := hcomp) =>
    simp only [hge, ↓reduceIte]
    rw [internet_long_eq, total_blocks_of_run hblocks, bind_ok]
    exact complement_of_run hcomp

/-- `checksum::internet` returns `out` if and only if an `InternetRun` yields `out`. -/
theorem internet_effect (bytes : Slice U8) (out : U16) :
    checksum.internet bytes = ok out ↔ InternetRun bytes out :=
  ⟨internet_to_run, internet_of_run⟩

end CodecEffect
