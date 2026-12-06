module

public import FictionetCodec.Groups.checksum_complement
public import CodecMeaning.Effect.SumShort
public import CodecMeaning.Effect.TotalBlocks
public import CodecMeaning.Effect.Complement
public import CodecMeaning.Effect.InternetLong
import Library

/-! # `checksum::internet`, the one place proofs read it

`internet` computes the RFC 1071 Internet checksum of `bytes`: slices shorter
than `SHORT_BYTES` take `sum_short` followed by `complement`; longer slices
take `internet_long`.

`internet_effect` states both branches as `InternetRun`, summing the call step
with the helpers run on that branch. This is the only file that unfolds
`checksum.internet`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_codec

set_option autoImplicit false

namespace CodecEffect

/-- What a run of `checksum::internet` answers and the steps it takes. -/
inductive InternetRun (bytes : Slice U8) : U16 → Nat → Prop
  | short {total : U64} {out : U16} {ws wc : Nat}
      (belowShort : Slice.len bytes < checksum.SHORT_BYTES)
      (sum : SumShortRun bytes total ws)
      (comp : ComplementRun bytes total out wc) :
      InternetRun bytes out (1 + ws + wc)
  | long {total : U64} {out : U16} {wt wc : Nat}
      (atLeastShort : ¬ Slice.len bytes < checksum.SHORT_BYTES)
      (blocks : TotalBlocksRun bytes total wt)
      (comp : ComplementRun bytes total out wc) :
      InternetRun bytes out (1 + (1 + wt + wc))

/-- Every run of `checksum::internet` produces the same value and step count. -/
theorem InternetRun.det {bytes : Slice U8} {out1 out2 : U16} {s1 s2 : Nat}
    (r1 : InternetRun bytes out1 s1) (r2 : InternetRun bytes out2 s2) :
    out1 = out2 ∧ s1 = s2 := by
  match r1, r2 with
  | .short (sum := hs1) (comp := hc1) .., .short (sum := hs2) (comp := hc2) .. =>
    obtain ⟨rfl, rfl⟩ := SumShortRun.det hs1 hs2
    obtain ⟨rfl, rfl⟩ := ComplementRun.det hc1 hc2
    exact ⟨rfl, rfl⟩
  | .short (belowShort := hlt1) .., .long (atLeastShort := hge2) .. => exact absurd hlt1 hge2
  | .long (atLeastShort := hge1) .., .short (belowShort := hlt2) .. => exact absurd hlt2 hge1
  | .long (blocks := hb1) (comp := hc1) .., .long (blocks := hb2) (comp := hc2) .. =>
    obtain ⟨rfl, rfl⟩ := TotalBlocksRun.det hb1 hb2
    obtain ⟨rfl, rfl⟩ := ComplementRun.det hc1 hc2
    exact ⟨rfl, rfl⟩

/-- Exact step count of `checksum::internet` from its input. -/
noncomputable def internetSteps (bytes : Slice U8) : Nat :=
  open Classical in
  if h : ∃ out w, InternetRun bytes out w then
    h.choose_spec.choose
  else 0

theorem internet_to_run {bytes : Slice U8} {out : U16}
    (h : checksum.internet bytes = ok out) :
    InternetRun bytes out (internetSteps bytes) := by
  have hrun : ∃ w, InternetRun bytes out w := by
    unfold checksum.internet at h
    by_cases hlt : Slice.len bytes < checksum.SHORT_BYTES
    · simp only [hlt, ↓reduceIte] at h
      obtain ⟨total, hs, hcomp⟩ := Library.bind_ok_inv h
      have hrs := sum_short_to_run hs
      have hrc := complement_to_run hcomp
      exact ⟨_, .short hlt hrs hrc⟩
    · simp only [hlt, ↓reduceIte] at h
      rw [internet_long_eq] at h
      obtain ⟨total, hb, hcomp⟩ := Library.bind_ok_inv h
      have hrb := total_blocks_to_run hb
      have hrc := complement_to_run hcomp
      exact ⟨_, .long hlt hrb hrc⟩
  obtain ⟨w, run⟩ := hrun
  have hst : internetSteps bytes = w := by
    unfold internetSteps
    have hex : ∃ o s, InternetRun bytes o s := ⟨out, w, run⟩
    simp only [hex, ↓reduceDIte]
    exact (InternetRun.det hex.choose_spec.choose_spec run).2
  rwa [hst]

theorem internet_of_run {bytes : Slice U8} {out : U16} {steps : Nat}
    (run : InternetRun bytes out steps) : checksum.internet bytes = ok out := by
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
    checksum.internet bytes = ok out ↔ InternetRun bytes out (internetSteps bytes) :=
  ⟨internet_to_run, internet_of_run⟩

end CodecEffect
