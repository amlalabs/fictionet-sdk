module

public import FictionetCodec.Groups.checksum_complement
public import CodecMeaning.Effect.AddWide
public import CodecMeaning.Effect.FoldTo16
public import CodecMeaning.Effect.Swapped
import Library

/-! # `checksum::complement`, the one place proofs read it

`complement` adds any trailing odd byte of `bytes` into `total` with `add_wide`,
folds to 16 bits with `fold_to_16`, swaps the two bytes with `swapped`, and
returns the bitwise complement.

`complement_effect` states its run as `ComplementRun`, summing the call step
with every helper run. This is the only file that unfolds
`checksum.complement`. -/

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

/-- Every `ComplementOddByte` reads the same optional byte. -/
theorem ComplementOddByte.det {bytes : Slice U8} {opt1 opt2 : Option U8}
    (r1 : ComplementOddByte bytes opt1) (r2 : ComplementOddByte bytes opt2) :
    opt1 = opt2 := by
  match r1, r2 with
  | .mk (mod2 := hm1) (sub := hs1) (get := hg1),
    .mk (mod2 := hm2) (sub := hs2) (get := hg2) =>
    rw [hm1, Result.ok.injEq] at hm2
    subst hm2
    rw [hs1, Result.ok.injEq] at hs2
    subst hs2
    rw [hg1, Result.ok.injEq] at hg2
    exact hg2

/-- Incorporating the optional odd byte into `total`. -/
inductive ComplementOddAdd (total : U64) : Option U8 → U64 → Nat → Prop
  | none : ComplementOddAdd total none total 0
  | some {byte : U8} {total1 : U64} {wa : Nat}
      (wide : AddWideRun total (core.convert.num.FromU64U8.from byte) total1 wa) :
      ComplementOddAdd total (some byte) total1 wa

/-- Every `ComplementOddAdd` produces the same total and step count. -/
theorem ComplementOddAdd.det {total out1 out2 : U64} {opt : Option U8} {s1 s2 : Nat}
    (r1 : ComplementOddAdd total opt out1 s1) (r2 : ComplementOddAdd total opt out2 s2) :
    out1 = out2 ∧ s1 = s2 := by
  match r1, r2 with
  | .none, .none => exact ⟨rfl, rfl⟩
  | .some (wide := hw1), .some (wide := hw2) => exact AddWideRun.det hw1 hw2

/-- What a run of `checksum::complement` answers and the steps it takes. -/
inductive ComplementRun (bytes : Slice U8) (total : U64) : U16 → Nat → Prop
  | mk {opt : Option U8} {total1 : U64} {wo : Nat}
      (oddByte : ComplementOddByte bytes opt)
      (oddAdd : ComplementOddAdd total opt total1 wo) :
      ComplementRun bytes total
        (~~~ (core.num.U16.rotate_left (foldTo16Value total1) 8#u32))
        (1 + wo + 1 + 1)

/-- Every run of `checksum::complement` produces the same value and step count. -/
theorem ComplementRun.det {bytes : Slice U8} {total : U64} {out1 out2 : U16} {s1 s2 : Nat}
    (r1 : ComplementRun bytes total out1 s1) (r2 : ComplementRun bytes total out2 s2) :
    out1 = out2 ∧ s1 = s2 := by
  match r1, r2 with
  | .mk (oddByte := hb1) (oddAdd := ha1), .mk (oddByte := hb2) (oddAdd := ha2) =>
    have hopt := ComplementOddByte.det hb1 hb2
    subst hopt
    obtain ⟨rfl, rfl⟩ := ComplementOddAdd.det ha1 ha2
    exact ⟨rfl, rfl⟩

/-- Exact step count of `checksum::complement` from its inputs. -/
noncomputable def complementSteps (bytes : Slice U8) (total : U64) : Nat :=
  open Classical in
  if h : ∃ out w, ComplementRun bytes total out w then
    h.choose_spec.choose
  else 0

theorem complement_to_run {bytes : Slice U8} {total : U64} {out : U16}
    (h : checksum.complement bytes total = ok out) :
    ComplementRun bytes total out (complementSteps bytes total) := by
  have hrun : ∃ w, ComplementRun bytes total out w := by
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
      exact ⟨_, .mk (.mk hmod hsub hget) .none⟩
    | some byte =>
      simp only [lift, bind_ok] at hodd
      have hrw := add_wide_to_run hodd
      exact ⟨_, .mk (.mk hmod hsub hget) (.some hrw)⟩
  obtain ⟨w, run⟩ := hrun
  have hst : complementSteps bytes total = w := by
    unfold complementSteps
    have hex : ∃ o s, ComplementRun bytes total o s := ⟨out, w, run⟩
    simp only [hex, ↓reduceDIte]
    exact (ComplementRun.det hex.choose_spec.choose_spec run).2
  rwa [hst]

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

private theorem odd_add_eval {total total1 : U64} {opt : Option U8} {steps : Nat}
    {α : Type} {f : U64 → Result α} (h : ComplementOddAdd total opt total1 steps) :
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

theorem complement_of_run {bytes : Slice U8} {total : U64} {out : U16} {steps : Nat}
    (run : ComplementRun bytes total out steps) : checksum.complement bytes total = ok out := by
  unfold checksum.complement
  match run with
  | .mk (oddByte := hoddByte) (oddAdd := hoddAdd) =>
    refine Eq.trans (odd_byte_eval hoddByte) (Eq.trans (odd_add_eval hoddAdd) ?_)
    rw [fold_to_16_eq, bind_ok, swapped_eq, bind_ok]

/-- `checksum::complement` returns `out` if and only if a `ComplementRun` yields `out`. -/
theorem complement_effect (bytes : Slice U8) (total : U64) (out : U16) :
    checksum.complement bytes total = ok out ↔
      ComplementRun bytes total out (complementSteps bytes total) :=
  ⟨complement_to_run, complement_of_run⟩

end CodecEffect
