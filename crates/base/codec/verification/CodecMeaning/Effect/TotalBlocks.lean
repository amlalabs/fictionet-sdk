module

public import FictionetCodec.Groups.checksum_total_blocks_loop
public import CodecMeaning.Effect.SumLe
public import CodecMeaning.Effect.SumLeHalves
public import CodecMeaning.Effect.FoldTo16
public import CoreProofs.Lemmas.Loop.Chunks
import Library
import all FictionetCodec.Groups.checksum_total_blocks_loop

/-! # `checksum::total_blocks`, the one place proofs read it

`total_blocks` splits `bytes` into `BLOCK_BYTES`-sized blocks, sums the
remainder with `sum_le`, and loops over each full block summing it with
`sum_le`, folding it to 16 bits with `fold_to_16`, and adding it into the
running total.

`total_blocks_effect` states every outcome as `TotalBlocksRun` (built from
`TotalBlocksLoopRun` via `Loop.LoopChunks`). This is the only file that unfolds
`checksum.total_blocks` or names `checksum.total_blocks_loop`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_codec

set_option autoImplicit false

namespace CodecEffect

/-- One body step of `total_blocks`'s loop over full blocks. -/
inductive TotalBlocksStep (block : Slice U8) (total : U64) : U64 → Prop
  | mk {raw total1 : U64}
      (sum : SumLeHalvesRun block raw)
      (add : total + core.convert.num.FromU64U16.from (foldTo16Value raw) = ok total1) :
      TotalBlocksStep block total total1

/-- What a run of `total_blocks`'s loop answers. -/
abbrev TotalBlocksLoopRun : core.slice.iter.ChunksExact U8 → U64 → U64 → Prop :=
  Loop.LoopChunks TotalBlocksStep

private theorem total_blocks_step_eval {block : Slice U8} {total total1 : U64} {α : Type} {f : U64 → Result α}
    (h : TotalBlocksStep block total total1) :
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
      TotalBlocksLoopRun blocks total out := by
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
      exact ⟨total1, .mk hrs hadd, h3⟩
    · intro hstep
      exact hstep.elim fun _ h1 => Eq.trans (total_blocks_step_eval h1.1) h1.2

private theorem total_blocks_loop_of_run {blocks : core.slice.iter.ChunksExact U8} {total out : U64} (run : TotalBlocksLoopRun blocks total out) :
    checksum.total_blocks_loop blocks total = ok out :=
  (total_blocks_loop_iff blocks total out).mpr run

/-- What a run of `checksum::total_blocks` answers. -/
inductive TotalBlocksRun (bytes : Slice U8) : U64 → Prop
  | mk {blocks : core.slice.iter.ChunksExact U8} {rem : Slice U8} {total0 out : U64}
      (chunks : core.slice.Slice.chunks_exact bytes checksum.BLOCK_BYTES = ok blocks)
      (remainder : core.slice.iter.ChunksExact.getRemainder blocks = ok rem)
      (remSum : SumLeHalvesRun rem total0)
      (loop : TotalBlocksLoopRun blocks total0 out) :
      TotalBlocksRun bytes out

theorem total_blocks_to_run {bytes : Slice U8} {out : U64}
    (h : checksum.total_blocks bytes = ok out) :
    TotalBlocksRun bytes out := by
  unfold checksum.total_blocks at h
  obtain ⟨blocks, hc, h1⟩ := Library.bind_ok_inv h
  obtain ⟨rem, hr, h2⟩ := Library.bind_ok_inv h1
  obtain ⟨total0, hsum, h3⟩ := Library.bind_ok_inv h2
  rw [sum_le_eq] at hsum
  have hrs := sum_le_halves_to_run hsum
  have hrl := (total_blocks_loop_iff blocks total0 out).mp h3
  exact .mk hc hr hrs hrl

theorem total_blocks_of_run {bytes : Slice U8} {out : U64}
    (run : TotalBlocksRun bytes out) : checksum.total_blocks bytes = ok out := by
  unfold checksum.total_blocks
  match run with
  | .mk (chunks := hc) (remainder := hr) (remSum := hsum) (loop := hloop) =>
    rw [hc, bind_ok, hr, bind_ok, sum_le_eq, sum_le_halves_of_run hsum, bind_ok]
    exact total_blocks_loop_of_run hloop

/-- `checksum::total_blocks` returns `out` if and only if a `TotalBlocksRun`
yields `out`. -/
theorem total_blocks_effect (bytes : Slice U8) (out : U64) :
    checksum.total_blocks bytes = ok out ↔ TotalBlocksRun bytes out :=
  ⟨total_blocks_to_run, total_blocks_of_run⟩

end CodecEffect
