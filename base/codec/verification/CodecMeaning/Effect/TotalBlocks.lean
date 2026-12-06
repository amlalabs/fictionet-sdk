module

public import FictionetCodec.Groups.checksum_total_blocks_loop
public import CodecMeaning.Effect.SumLe
public import CodecMeaning.Effect.SumLeHalves
public import CodecMeaning.Effect.FoldTo16
public import CoreProofs.Lemmas.Loop.Chunks
import Library

/-! # `checksum::total_blocks`, the one place proofs read it

`total_blocks` splits `bytes` into `BLOCK_BYTES`-sized blocks, sums the
remainder with `sum_le`, and loops over each full block summing it with
`sum_le`, folding it to 16 bits with `fold_to_16`, and adding it into the
running total.

`total_blocks_effect` states every outcome as `TotalBlocksRun` (built from
`TotalBlocksLoopRun` via `Loop.LoopChunks`), summing every loop iteration and
helper call. This is the only file that unfolds `checksum.total_blocks` or
names `checksum.total_blocks_loop`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_codec

set_option autoImplicit false

namespace CodecEffect

/-- One body step of `total_blocks`'s loop over full blocks. -/
inductive TotalBlocksStep (block : Slice U8) (total : U64) : U64 → Nat → Prop
  | mk {raw total1 : U64} {wh : Nat}
      (sum : SumLeHalvesRun block raw wh)
      (add : total + core.convert.num.FromU64U16.from (foldTo16Value raw) = ok total1) :
      TotalBlocksStep block total total1 ((1 + wh) + 1)

/-- Every body step of `total_blocks`'s loop produces the same total and step count. -/
theorem TotalBlocksStep.det {block : Slice U8} {total out1 out2 : U64} {s1 s2 : Nat}
    (r1 : TotalBlocksStep block total out1 s1) (r2 : TotalBlocksStep block total out2 s2) :
    out1 = out2 ∧ s1 = s2 := by
  match r1, r2 with
  | .mk (sum := hs1) (add := ha1), .mk (sum := hs2) (add := ha2) =>
    obtain ⟨rfl, rfl⟩ := SumLeHalvesRun.det hs1 hs2
    rw [ha1, Result.ok.injEq] at ha2
    exact ⟨ha2, rfl⟩

/-- What a run of `total_blocks`'s loop answers and the steps it takes. -/
abbrev TotalBlocksLoopRun : core.slice.iter.ChunksExact U8 → U64 → U64 → Nat → Prop :=
  Loop.LoopChunks TotalBlocksStep

/-- Every run of `total_blocks`'s loop produces the same total and step count. -/
theorem TotalBlocksLoopRun.det {blocks : core.slice.iter.ChunksExact U8}
    {total out1 out2 : U64} {s1 s2 : Nat}
    (r1 : TotalBlocksLoopRun blocks total out1 s1)
    (r2 : TotalBlocksLoopRun blocks total out2 s2) :
    out1 = out2 ∧ s1 = s2 :=
  Loop.LoopChunks.det r1 r2 (fun _ _ _ _ _ _ h1 h2 => TotalBlocksStep.det h1 h2)

private theorem total_blocks_step_eval {block : Slice U8} {total total1 : U64}
    {steps : Nat} {α : Type} {f : U64 → Result α}
    (h : TotalBlocksStep block total total1 steps) :
    (do
      let i ← checksum.sum_le block
      let i1 ← checksum.fold_to_16 i
      let i2 ← lift (core.convert.num.FromU64U16.from i1)
      let t1 ← total + i2
      f t1) = f total1 := by
  match h with
  | .mk (sum := hsum) (add := hadd) =>
    rw [sum_le_eq, sum_le_halves_of_run hsum, bind_ok, fold_to_16_eq, bind_ok]
    simp only [lift, bind_ok]
    rw [hadd, bind_ok]

private theorem total_blocks_loop_iff (blocks : core.slice.iter.ChunksExact U8) (total out : U64) :
    checksum.total_blocks_loop blocks total = ok out ↔
      ∃ steps, TotalBlocksLoopRun blocks total out steps := by
  refine Loop.loopChunks_iff checksum.total_blocks_loop TotalBlocksStep ?_ ?_ blocks total out
  · intro it it1 acc r hnext
    conv_lhs => rw [checksum.total_blocks_loop, hnext, bind_ok]
    simp only [uncurry_apply_pair]
    exact ⟨fun h => (Library.ok_inj h).symm, fun h => by rw [h]⟩
  · intro it it1 block acc r hnext
    conv_lhs => rw [checksum.total_blocks_loop, hnext, bind_ok]
    conv_lhs => simp only [uncurry_apply_pair]
    constructor
    · intro h
      obtain ⟨raw, hsum, h1⟩ := Library.bind_ok_inv h
      rw [sum_le_eq] at hsum
      have hrs := sum_le_halves_to_run hsum
      rw [fold_to_16_eq, bind_ok] at h1
      simp only [lift, bind_ok] at h1
      obtain ⟨total1, hadd, h3⟩ := Library.bind_ok_inv h1
      exact ⟨total1, ⟨_, .mk hrs hadd⟩, h3⟩
    · intro hstep
      exact hstep.elim fun _ h1 =>
        h1.1.elim fun _ st =>
          Eq.trans (total_blocks_step_eval st) h1.2

private theorem total_blocks_loop_of_run {blocks : core.slice.iter.ChunksExact U8} {total out : U64}
    {steps : Nat} (run : TotalBlocksLoopRun blocks total out steps) :
    checksum.total_blocks_loop blocks total = ok out :=
  (total_blocks_loop_iff blocks total out).mpr ⟨steps, run⟩

/-- What a run of `checksum::total_blocks` answers and the steps it takes. -/
inductive TotalBlocksRun (bytes : Slice U8) : U64 → Nat → Prop
  | mk {blocks : core.slice.iter.ChunksExact U8} {rem : Slice U8} {total0 out : U64}
      {wr wl : Nat}
      (chunks : core.slice.Slice.chunks_exact bytes checksum.BLOCK_BYTES = ok blocks)
      (remainder : core.slice.iter.ChunksExact.getRemainder blocks = ok rem)
      (remSum : SumLeHalvesRun rem total0 wr)
      (loop : TotalBlocksLoopRun blocks total0 out wl) :
      TotalBlocksRun bytes out (1 + (1 + wr) + wl)

/-- Every run of `checksum::total_blocks` produces the same total and step count. -/
theorem TotalBlocksRun.det {bytes : Slice U8} {out1 out2 : U64} {s1 s2 : Nat}
    (r1 : TotalBlocksRun bytes out1 s1) (r2 : TotalBlocksRun bytes out2 s2) :
    out1 = out2 ∧ s1 = s2 := by
  match r1, r2 with
  | .mk (chunks := hc1) (remainder := hr1) (remSum := hs1) (loop := hl1),
    .mk (chunks := hc2) (remainder := hr2) (remSum := hs2) (loop := hl2) =>
    rw [hc1, Result.ok.injEq] at hc2
    subst hc2
    rw [hr1, Result.ok.injEq] at hr2
    subst hr2
    obtain ⟨rfl, rfl⟩ := SumLeHalvesRun.det hs1 hs2
    obtain ⟨rfl, rfl⟩ := TotalBlocksLoopRun.det hl1 hl2
    exact ⟨rfl, rfl⟩

/-- Exact step count of `checksum::total_blocks` from its input. -/
noncomputable def totalBlocksSteps (bytes : Slice U8) : Nat :=
  open Classical in
  if h : ∃ out w, TotalBlocksRun bytes out w then
    h.choose_spec.choose
  else 0

theorem total_blocks_to_run {bytes : Slice U8} {out : U64}
    (h : checksum.total_blocks bytes = ok out) :
    TotalBlocksRun bytes out (totalBlocksSteps bytes) := by
  have hrun : ∃ w, TotalBlocksRun bytes out w := by
    unfold checksum.total_blocks at h
    obtain ⟨blocks, hc, h1⟩ := Library.bind_ok_inv h
    obtain ⟨rem, hr, h2⟩ := Library.bind_ok_inv h1
    obtain ⟨total0, hsum, h3⟩ := Library.bind_ok_inv h2
    rw [sum_le_eq] at hsum
    have hrs := sum_le_halves_to_run hsum
    obtain ⟨wl, hrl⟩ := (total_blocks_loop_iff blocks total0 out).mp h3
    exact ⟨_, .mk hc hr hrs hrl⟩
  obtain ⟨w, run⟩ := hrun
  have hst : totalBlocksSteps bytes = w := by
    unfold totalBlocksSteps
    have hex : ∃ o s, TotalBlocksRun bytes o s := ⟨out, w, run⟩
    simp only [hex, ↓reduceDIte]
    exact (TotalBlocksRun.det hex.choose_spec.choose_spec run).2
  rwa [hst]

theorem total_blocks_of_run {bytes : Slice U8} {out : U64} {steps : Nat}
    (run : TotalBlocksRun bytes out steps) : checksum.total_blocks bytes = ok out := by
  unfold checksum.total_blocks
  match run with
  | .mk (chunks := hc) (remainder := hr) (remSum := hsum) (loop := hloop) =>
    rw [hc, bind_ok, hr, bind_ok, sum_le_eq, sum_le_halves_of_run hsum, bind_ok]
    exact total_blocks_loop_of_run hloop

/-- `checksum::total_blocks` returns `out` if and only if a `TotalBlocksRun`
yields `out`. -/
theorem total_blocks_effect (bytes : Slice U8) (out : U64) :
    checksum.total_blocks bytes = ok out ↔ TotalBlocksRun bytes out (totalBlocksSteps bytes) :=
  ⟨total_blocks_to_run, total_blocks_of_run⟩

end CodecEffect
