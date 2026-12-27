module

public import FictionetCodec.Groups.checksum_add_words_loop
public import CodecMeaning.Effect.LeWordAt
public import CodecMeaning.Effect.AddCarry
public import CodecMeaning.Effect.WithCarry
public import CoreProofs.Lemmas.Loop.For
import Library
import all FictionetCodec.Groups.checksum_add_words_loop

/-! # `checksum::add_words`, the one place proofs read it

`add_words` adds `count` eight-byte words from `span` into `sum` in a loop
carrying the overflow bit between words, then folds the final carry back with
`with_carry`.

`add_words_effect` states every outcome as `AddWordsRun` (built from
`AddWordsLoopRun` via `Loop.LoopFold`). This is the only file that unfolds
`checksum.add_words` or names `checksum.add_words_loop`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_codec

set_option autoImplicit false

namespace CodecEffect

/-- One body step of `add_words`: compute `8 * word`, read the word, and add it
with the incoming carry. -/
inductive AddWordsStep (span : Slice U8) (total : U64) (carry : Bool) (word : Usize) :
    (U64 × Bool) → Prop
  | mk {idx : Usize} {val total1 : U64} {carry1 : Bool}
      (offset : 8#usize * word = ok idx)
      (read : LeWordAtRun span idx val)
      (add : AddCarryRun total val carry (total1, carry1)) :
      AddWordsStep span total carry word (total1, carry1)

/-- What a run of `add_words`'s loop answers. -/
abbrev AddWordsLoopRun (span : Slice U8) (count : Usize) (total : U64) (carry : Bool)
    (word : Usize) (out : U64 × Bool) : Prop :=
  Loop.LoopFold count (fun i acc acc' => AddWordsStep span acc.1 acc.2 i acc')
    word (total, carry) out

private theorem add_words_step_eval {span : Slice U8} {total total1 : U64}
    {carry carry1 : Bool} {word : Usize} {α : Type}
    {f : U64 → Bool → Result α}
    (h : AddWordsStep span total carry word (total1, carry1)) :
    (do
      let i ← 8#usize * word
      let i1 ← checksum.le_word_at span i
      let (t1, c1) ← checksum.add_carry total i1 carry
      f t1 c1) = f total1 carry1 := by
  match h with
  | .mk (offset := hmul) (read := hword) (add := hadd) =>
    rw [hmul, bind_ok, le_word_at_of_run hword, bind_ok, add_carry_of_run hadd, bind_ok]
    simp only [uncurry_apply_pair]

private theorem add_words_loop_iff (span : Slice U8) (count : Usize)
    (total : U64) (carry : Bool) (word : Usize) (out : U64 × Bool) :
    checksum.add_words_loop span count total carry word = ok out ↔
      AddWordsLoopRun span count total carry word out := by
  refine Loop.loopFold_iff
    (fun acc i => checksum.add_words_loop span count acc.1 acc.2 i) count
    (fun i acc acc' => AddWordsStep span acc.1 acc.2 i acc') ?_ ?_ word (total, carry) out
  · intro acc i r past
    rcases acc with ⟨t, c⟩
    dsimp only
    have hnot : ¬ i < count := fun h => past (by scalar_tac)
    conv_lhs => rw [checksum.add_words_loop]
    simp only [hnot, ↓reduceIte]
    exact ⟨fun h => (Library.ok_inj h).symm, fun h => by rw [h]⟩
  · intro acc i i1 r below inc
    rcases acc with ⟨t, c⟩
    dsimp only
    have hlt : i < count := by scalar_tac
    conv_lhs => rw [checksum.add_words_loop]
    simp only [hlt, ↓reduceIte]
    constructor
    · intro h
      obtain ⟨idx, hmul, h1⟩ := Library.bind_ok_inv h
      obtain ⟨val, hword, h2⟩ := Library.bind_ok_inv h1
      have hrw := le_word_at_to_run hword
      obtain ⟨⟨total1, carry1⟩, hadd, h3⟩ := Library.bind_ok_inv h2
      simp only [uncurry_apply_pair] at h3
      have hra := add_carry_to_run hadd
      obtain ⟨word1, hinc, h4⟩ := Library.bind_ok_inv h3
      rw [inc] at hinc
      cases Library.ok_inj hinc
      exact ⟨(total1, carry1), .mk hmul hrw hra, h4⟩
    · intro hstep
      exact hstep.elim fun acc1 h1 =>
        Eq.trans (add_words_step_eval (total1 := acc1.1) (carry1 := acc1.2) h1.1)
          (by rw [inc, bind_ok]; exact h1.2)

private theorem add_words_loop_of_run {span : Slice U8} {count : Usize}
    {total : U64} {carry : Bool} {word : Usize} {out : U64 × Bool}
    (run : AddWordsLoopRun span count total carry word out) :
    checksum.add_words_loop span count total carry word = ok out :=
  (add_words_loop_iff span count total carry word out).mpr run

/-- What a run of `checksum::add_words` answers. -/
inductive AddWordsRun (sum : U64) (span : Slice U8) (count : Usize) : U64 → Prop
  | mk {total out : U64} {carry : Bool}
      (loop : AddWordsLoopRun span count sum false 0#usize (total, carry))
      (finish : WithCarryRun total carry out) :
      AddWordsRun sum span count out

theorem add_words_to_run {sum : U64} {span : Slice U8} {count : Usize} {out : U64}
    (h : checksum.add_words sum span count = ok out) :
    AddWordsRun sum span count out := by
  unfold checksum.add_words at h
  obtain ⟨⟨total, carry⟩, hl, hret⟩ := Library.bind_ok_inv h
  simp only [uncurry_apply_pair] at hret
  have hrl := (add_words_loop_iff span count sum false 0#usize (total, carry)).mp hl
  have hrc := with_carry_to_run hret
  exact .mk hrl hrc

theorem add_words_of_run {sum : U64} {span : Slice U8} {count : Usize} {out : U64}
    (run : AddWordsRun sum span count out) :
    checksum.add_words sum span count = ok out := by
  unfold checksum.add_words
  match run with
  | .mk (loop := hloop) (finish := hcarry) =>
    rw [add_words_loop_of_run hloop, bind_ok]
    simp only [uncurry_apply_pair]
    exact with_carry_of_run hcarry

/-- `checksum::add_words` returns `out` if and only if an `AddWordsRun` yields `out`. -/
theorem add_words_effect (sum : U64) (span : Slice U8) (count : Usize) (out : U64) :
    checksum.add_words sum span count = ok out ↔
      AddWordsRun sum span count out :=
  ⟨add_words_to_run, add_words_of_run⟩

end CodecEffect
