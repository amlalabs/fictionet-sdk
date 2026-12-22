module

public import FictionetCodec.Groups.checksum_le_word
public import CodecMeaning.Effect.LeWord
public import CodecMeaning.Effect.ByteIn
public import CoreProofs.Lemmas.Loop.Chunks
import Library
public import FictionetCodec.Groups.checksum_sum_le_halves_loop0
import all FictionetCodec.Groups.checksum_sum_le_halves_loop0

/-! # `checksum::sum_le_halves`, the one place proofs read it

`sum_le_halves` sums the eight-byte chunks of a slice into wrapping `full` and
`high` accumulators (`loop0`), separates the low and high 32-bit halves, and
adds any remaining two-byte pairs (`loop1`).

`sum_le_halves_effect` states every outcome as `SumLeHalvesRun` (built from
`SumLeHalvesLoop0Run` and `SumLeHalvesLoop1Run` via `Loop.LoopChunks`). This is
the only file that unfolds `checksum.sum_le_halves` or names
`sum_le_halves_loop0` or `sum_le_halves_loop1`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_codec

set_option autoImplicit false

namespace CodecEffect

/-- One body step of `sum_le_halves`'s eight-byte word loop. -/
inductive SumLeHalvesLoop0Step (word : Slice U8) (acc : U64 × U64) : (U64 × U64) → Prop
  | mk {value hi : U64}
      (decode : LeWordRun word value)
      (shift : value >>> 32#i32 = ok hi) :
      SumLeHalvesLoop0Step word acc
        (core.num.U64.wrapping_add acc.1 value, core.num.U64.wrapping_add acc.2 hi)

/-- What a run of `sum_le_halves`'s eight-byte word loop answers. -/
abbrev SumLeHalvesLoop0Run (words : core.slice.iter.ChunksExact U8) (full high : U64)
    (out : U64 × U64) : Prop :=
  Loop.LoopChunks SumLeHalvesLoop0Step words (full, high) out

private structure Loop0Out where
  iter : core.slice.iter.ChunksExact U8
  full : U64
  high : U64

private def mkLoop0Out (t : core.slice.iter.ChunksExact U8 × U64 × U64) : Loop0Out :=
  { iter := t.1, full := t.2.1, high := t.2.2 }

private theorem mkLoop0Out_eq (t : core.slice.iter.ChunksExact U8 × U64 × U64) :
    ((mkLoop0Out t).iter, (mkLoop0Out t).full, (mkLoop0Out t).high) = t := rfl

private theorem bind_loop0_ok_inv {α : Type}
    {m : Result (core.slice.iter.ChunksExact U8 × U64 × U64)}
    {k : core.slice.iter.ChunksExact U8 × U64 × U64 → Result α} {out : α}
    (h : (m >>= k) = ok out) :
    ∃ o : Loop0Out, m = ok (o.iter, o.full, o.high) ∧ k (o.iter, o.full, o.high) = ok out := by
  obtain ⟨t, hm, hk⟩ := Library.bind_ok_inv h
  exact ⟨mkLoop0Out t, by rw [mkLoop0Out_eq]; exact hm, by rw [mkLoop0Out_eq]; exact hk⟩

private theorem loop0_step_eval {word : Slice U8} {f0 g0 : U64} {acc1 : U64 × U64} {α : Type} {f : U64 → U64 → Result α}
    (h : SumLeHalvesLoop0Step word (f0, g0) acc1) :
    (do
      let value ← checksum.le_word word
      let full1 ← lift (core.num.U64.wrapping_add f0 value)
      let i ← value >>> 32#i32
      let high1 ← lift (core.num.U64.wrapping_add g0 i)
      f full1 high1) = f acc1.1 acc1.2 := by
  match h with
  | .mk (decode := hrw) (shift := hshr) =>
    rw [le_word_of_run hrw, bind_ok]
    simp only [lift, bind_ok]
    rw [hshr, bind_ok]

private theorem sum_le_halves_loop0_iff (words : core.slice.iter.ChunksExact U8)
    (full high : U64) (out : core.slice.iter.ChunksExact U8 × U64 × U64) :
    checksum.sum_le_halves_loop0 words full high = ok out ↔
      out.1 = { words with chunks := [] } ∧
        SumLeHalvesLoop0Run words full high out.2 := by
  refine Loop.loopChunksIter_iff
    (fun it acc => checksum.sum_le_halves_loop0 it acc.1 acc.2)
    SumLeHalvesLoop0Step ?_ ?_ words (full, high) out
  · intro it it1 acc r hnext
    rcases acc with ⟨f0, g0⟩
    dsimp only
    conv_lhs => rw [checksum.sum_le_halves_loop0, hnext, bind_ok]
    simp only [uncurry_apply_pair]
    exact ⟨fun h => (Library.ok_inj h).symm, fun h => by rw [h]⟩
  · intro it it1 word acc r hnext
    rcases acc with ⟨f0, g0⟩
    dsimp only
    conv_lhs => rw [checksum.sum_le_halves_loop0, hnext, bind_ok]
    conv_lhs => simp only [uncurry_apply_pair]
    constructor
    · intro h
      obtain ⟨val, hw, h1⟩ := Library.bind_ok_inv h
      have hrw := le_word_to_run hw
      simp only [lift, bind_ok] at h1
      obtain ⟨hi, hshr, h2⟩ := Library.bind_ok_inv h1
      exact ⟨(core.num.U64.wrapping_add f0 val, core.num.U64.wrapping_add g0 hi),
        .mk hrw hshr, h2⟩
    · intro hstep
      exact hstep.elim fun _ h1 =>
        Eq.trans (loop0_step_eval (f := checksum.sum_le_halves_loop0 it1) h1.1) h1.2

private theorem sum_le_halves_loop0_of_run {words : core.slice.iter.ChunksExact U8} {full high : U64}
    {out : U64 × U64}
    (run : SumLeHalvesLoop0Run words full high out) :
    checksum.sum_le_halves_loop0 words full high = ok ({ words with chunks := [] }, out.1, out.2) :=
  (sum_le_halves_loop0_iff words full high ({ words with chunks := [] }, out.1, out.2)).mpr
    ⟨rfl, run⟩

private theorem sum_le_halves_loop0_to_run {words : core.slice.iter.ChunksExact U8} {full high : U64}
    {out : core.slice.iter.ChunksExact U8 × U64 × U64}
    (h : checksum.sum_le_halves_loop0 words full high = ok out) :
    out.1 = { words with chunks := [] } ∧
      SumLeHalvesLoop0Run words full high (out.2.1, out.2.2) :=
  (sum_le_halves_loop0_iff words full high out).mp h

/-- One body step of `sum_le_halves`'s two-byte pair loop. -/
inductive SumLeHalvesLoop1Step (pair : Slice U8) (sum : U64) : U64 → Prop
  | mk {b0 b1 : U8} {sum1 : U64}
      (byte0 : ByteInRun pair 0#usize b0)
      (byte1 : ByteInRun pair 1#usize b1)
      (add : sum +
        core.convert.num.FromU64U16.from
          (core.num.U16.from_le_bytes (Std.Array.make 2#usize [b0, b1])) = ok sum1) :
      SumLeHalvesLoop1Step pair sum sum1

/-- What a run of `sum_le_halves`'s two-byte pair loop answers. -/
abbrev SumLeHalvesLoop1Run : core.slice.iter.ChunksExact U8 → U64 → U64 → Prop :=
  Loop.LoopChunks SumLeHalvesLoop1Step

private theorem loop1_step_eval {pair : Slice U8} {sum sum1 : U64}
    {α : Type} {f : U64 → Result α} (h : SumLeHalvesLoop1Step pair sum sum1) :
    (do
      let i ← checksum.byte_in pair 0#usize
      let i1 ← checksum.byte_in pair 1#usize
      let i2 ← lift (core.num.U16.from_le_bytes (Std.Array.make 2#usize [i, i1]))
      let i3 ← lift (core.convert.num.FromU64U16.from i2)
      let s1 ← sum + i3
      f s1) = f sum1 := by
  match h with
  | .mk (byte0 := hb0) (byte1 := hb1) (add := hadd) =>
    rw [byte_in_of_run hb0, bind_ok, byte_in_of_run hb1, bind_ok]
    simp only [lift, bind_ok]
    rw [hadd, bind_ok]

private theorem sum_le_halves_loop1_iff (pairs : core.slice.iter.ChunksExact U8) (sum out : U64) :
    checksum.sum_le_halves_loop1 pairs sum = ok out ↔
      SumLeHalvesLoop1Run pairs sum out := by
  refine Loop.loopChunks_iff checksum.sum_le_halves_loop1 SumLeHalvesLoop1Step ?_ ?_ pairs sum out
  · intro it it1 acc r hnext
    conv_lhs => rw [checksum.sum_le_halves_loop1, hnext, bind_ok]
    simp only [uncurry_apply_pair]
    exact ⟨fun h => (Library.ok_inj h).symm, fun h => by rw [h]⟩
  · intro it it1 pair acc r hnext
    conv_lhs => rw [checksum.sum_le_halves_loop1, hnext, bind_ok]
    conv_lhs => simp only [uncurry_apply_pair]
    constructor
    · intro h
      obtain ⟨b0, hb0, h1⟩ := Library.bind_ok_inv h
      have hrb0 := byte_in_to_run hb0
      obtain ⟨b1, hb1, h2⟩ := Library.bind_ok_inv h1
      have hrb1 := byte_in_to_run hb1
      simp only [lift, bind_ok] at h2
      obtain ⟨sum1, hadd, h3⟩ := Library.bind_ok_inv h2
      exact ⟨sum1, .mk hrb0 hrb1 hadd, h3⟩
    · intro hstep
      exact hstep.elim fun _ h1 => Eq.trans (loop1_step_eval h1.1) h1.2

private theorem sum_le_halves_loop1_of_run {pairs : core.slice.iter.ChunksExact U8} {sum out : U64} (run : SumLeHalvesLoop1Run pairs sum out) :
    checksum.sum_le_halves_loop1 pairs sum = ok out :=
  (sum_le_halves_loop1_iff pairs sum out).mpr run

/-- First half of `sum_le_halves`: split into eight-byte chunks, run `loop0`,
and combine the low and high 32-bit half sums. -/
inductive SumLeHalvesWordsPart (bytes : Slice U8) :
    (core.slice.iter.ChunksExact U8 × U64) → Prop
  | mk {words : core.slice.iter.ChunksExact U8} {full high hiShifted sum : U64}
      (chunks : core.slice.Slice.chunks_exact bytes 8#usize = ok words)
      (loop0 : SumLeHalvesLoop0Run words 0#u64 0#u64 (full, high))
      (shift : high <<< 32#i32 = ok hiShifted)
      (combine : core.num.U64.wrapping_sub full hiShifted + high = ok sum) :
      SumLeHalvesWordsPart bytes ({ words with chunks := [] }, sum)

/-- Second half of `sum_le_halves`: take the remainder slice, split into two-byte
pairs, and run `loop1`. -/
inductive SumLeHalvesPairsPart (words1 : core.slice.iter.ChunksExact U8) (sum : U64) :
    U64 → Prop
  | mk {rem : Slice U8} {pairs : core.slice.iter.ChunksExact U8} {out : U64}
      (remainder : core.slice.iter.ChunksExact.getRemainder words1 = ok rem)
      (chunks : core.slice.Slice.chunks_exact rem 2#usize = ok pairs)
      (loop1 : SumLeHalvesLoop1Run pairs sum out) :
      SumLeHalvesPairsPart words1 sum out

/-- What a run of `checksum::sum_le_halves` answers. -/
inductive SumLeHalvesRun (bytes : Slice U8) : U64 → Prop
  | mk {words1 : core.slice.iter.ChunksExact U8} {sum out : U64}
      (words : SumLeHalvesWordsPart bytes (words1, sum))
      (pairs : SumLeHalvesPairsPart words1 sum out) :
      SumLeHalvesRun bytes out

theorem sum_le_halves_to_run {bytes : Slice U8} {out : U64}
    (h : checksum.sum_le_halves bytes = ok out) :
    SumLeHalvesRun bytes out := by
  unfold checksum.sum_le_halves at h
  obtain ⟨words, hc8, h1⟩ := Library.bind_ok_inv h
  obtain ⟨o, hl0, h2⟩ := bind_loop0_ok_inv h1
  simp only [uncurry_apply_pair] at h2
  obtain ⟨hw1, hrl0⟩ := sum_le_halves_loop0_to_run hl0
  simp only at hw1
  obtain ⟨hiShifted, hshl, h3⟩ := Library.bind_ok_inv h2
  simp only [lift, bind_ok] at h3
  obtain ⟨sum, hsum, h4⟩ := Library.bind_ok_inv h3
  rw [hw1] at h4
  obtain ⟨rem, hrem, h5⟩ := Library.bind_ok_inv h4
  obtain ⟨pairs, hc2, h6⟩ := Library.bind_ok_inv h5
  have hrl1 := (sum_le_halves_loop1_iff pairs sum out).mp h6
  exact .mk (.mk hc8 hrl0 hshl hsum) (.mk hrem hc2 hrl1)

private theorem words_part_eval {bytes : Slice U8} {words1 : core.slice.iter.ChunksExact U8}
    {sum : U64} {α : Type} {f : core.slice.iter.ChunksExact U8 → U64 → Result α}
    (h : SumLeHalvesWordsPart bytes (words1, sum)) :
    (do
      let words ← core.slice.Slice.chunks_exact bytes 8#usize
      let (w1, full, high) ← checksum.sum_le_halves_loop0 words 0#u64 0#u64
      let i ← high <<< 32#i32
      let i1 ← lift (core.num.U64.wrapping_sub full i)
      let s ← i1 + high
      f w1 s) = f words1 sum := by
  match h with
  | .mk (chunks := hc8) (loop0 := hloop0) (shift := hshl) (combine := hsum) =>
    rw [hc8, bind_ok, sum_le_halves_loop0_of_run hloop0, bind_ok]
    simp only [uncurry_apply_pair]
    rw [hshl, bind_ok]
    simp only [lift, bind_ok]
    rw [hsum, bind_ok]

private theorem pairs_part_eval {words1 : core.slice.iter.ChunksExact U8} {sum out : U64} (h : SumLeHalvesPairsPart words1 sum out) :
    (do
      let s ← core.slice.iter.ChunksExact.getRemainder words1
      let pairs ← core.slice.Slice.chunks_exact s 2#usize
      checksum.sum_le_halves_loop1 pairs sum) = ok out := by
  match h with
  | .mk (remainder := hrem) (chunks := hc2) (loop1 := hloop1) =>
    rw [hrem, bind_ok, hc2, bind_ok]
    exact sum_le_halves_loop1_of_run hloop1

theorem sum_le_halves_of_run {bytes : Slice U8} {out : U64}
    (run : SumLeHalvesRun bytes out) : checksum.sum_le_halves bytes = ok out := by
  unfold checksum.sum_le_halves
  match run with
  | .mk (words := hwords) (pairs := hpairs) =>
    exact Eq.trans (words_part_eval hwords) (pairs_part_eval hpairs)

/-- `checksum::sum_le_halves` returns `out` if and only if a
`SumLeHalvesRun` yields `out`. -/
theorem sum_le_halves_effect (bytes : Slice U8) (out : U64) :
    checksum.sum_le_halves bytes = ok out ↔
      SumLeHalvesRun bytes out :=
  ⟨sum_le_halves_to_run, sum_le_halves_of_run⟩

end CodecEffect
