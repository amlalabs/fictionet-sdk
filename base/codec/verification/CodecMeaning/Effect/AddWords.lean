module

public import FictionetCodec.Groups.checksum_add_words_loop
public import CodecMeaning.Effect.LeWordAt
public import CodecMeaning.Effect.AddCarry
public import CodecMeaning.Effect.WithCarry
public import CoreProofs.Lemmas.Loop.Steps
import Library

/-! # `checksum::add_words`, the one place proofs read it

`add_words` adds `count` eight-byte words from `span` into `sum` in a loop
carrying the overflow bit between words, then folds the final carry back with
`with_carry`.

`add_words_effect` states every outcome as `AddWordsRun` (built from
`AddWordsLoopRun` via `Loop.LoopFoldSteps`), summing each loop iteration and
helper call. This is the only file that unfolds `checksum.add_words` or names
`checksum.add_words_loop`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_codec

set_option autoImplicit false

namespace CodecEffect

/-- One body step of `add_words`: compute `8 * word`, read the word, and add it
with the incoming carry. -/
inductive AddWordsStep (span : Slice U8) (total : U64) (carry : Bool) (word : Usize) :
    (U64 × Bool) → Nat → Prop
  | mk {idx : Usize} {val total1 : U64} {carry1 : Bool} {ww wa : Nat}
      (offset : 8#usize * word = ok idx)
      (read : LeWordAtRun span idx val ww)
      (add : AddCarryRun total val carry (total1, carry1) wa) :
      AddWordsStep span total carry word (total1, carry1) (ww + wa)

/-- Every body step of `add_words` produces the same pair and step count. -/
theorem AddWordsStep.det {span : Slice U8} {total : U64} {carry : Bool} {word : Usize}
    {out1 out2 : U64 × Bool} {s1 s2 : Nat}
    (r1 : AddWordsStep span total carry word out1 s1)
    (r2 : AddWordsStep span total carry word out2 s2) :
    out1 = out2 ∧ s1 = s2 := by
  match r1, r2 with
  | .mk (offset := hm1) (read := hw1) (add := ha1),
    .mk (offset := hm2) (read := hw2) (add := ha2) =>
    rw [hm1, Result.ok.injEq] at hm2
    subst hm2
    obtain ⟨rfl, rfl⟩ := LeWordAtRun.det hw1 hw2
    obtain ⟨hp, rfl⟩ := AddCarryRun.det ha1 ha2
    exact ⟨hp, rfl⟩

/-- What a run of `add_words`'s loop answers and the steps it takes. -/
abbrev AddWordsLoopRun (span : Slice U8) (count : Usize) (total : U64) (carry : Bool)
    (word : Usize) (out : U64 × Bool) (steps : Nat) : Prop :=
  Loop.LoopFoldSteps count (fun i acc acc' w => AddWordsStep span acc.1 acc.2 i acc' w)
    word (total, carry) out steps

/-- Every run of `add_words`'s loop produces the same pair and step count. -/
theorem AddWordsLoopRun.det {span : Slice U8} {count : Usize}
    {total : U64} {carry : Bool} {word : Usize}
    {out1 out2 : U64 × Bool} {s1 s2 : Nat}
    (r1 : AddWordsLoopRun span count total carry word out1 s1)
    (r2 : AddWordsLoopRun span count total carry word out2 s2) :
    out1 = out2 ∧ s1 = s2 :=
  Loop.LoopFoldSteps.det r1 r2 (fun _ _ _ _ _ _ h1 h2 => AddWordsStep.det h1 h2)

private theorem add_words_step_eval {span : Slice U8} {total total1 : U64}
    {carry carry1 : Bool} {word : Usize} {steps : Nat} {α : Type}
    {f : U64 → Bool → Result α}
    (h : AddWordsStep span total carry word (total1, carry1) steps) :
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
      ∃ steps, AddWordsLoopRun span count total carry word out steps := by
  refine Loop.loopFoldSteps_iff
    (fun acc i => checksum.add_words_loop span count acc.1 acc.2 i) count
    (fun i acc acc' w => AddWordsStep span acc.1 acc.2 i acc' w) ?_ ?_ word (total, carry) out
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
      exact ⟨(total1, carry1), ⟨_, .mk hmul hrw hra⟩, h4⟩
    · intro hstep
      exact hstep.elim fun acc1 h1 =>
        h1.1.elim fun _ st =>
          Eq.trans (add_words_step_eval (total1 := acc1.1) (carry1 := acc1.2) st)
            (by rw [inc, bind_ok]; exact h1.2)

private theorem add_words_loop_of_run {span : Slice U8} {count : Usize}
    {total : U64} {carry : Bool} {word : Usize} {out : U64 × Bool} {steps : Nat}
    (run : AddWordsLoopRun span count total carry word out steps) :
    checksum.add_words_loop span count total carry word = ok out :=
  (add_words_loop_iff span count total carry word out).mpr ⟨steps, run⟩

/-- What a run of `checksum::add_words` answers and the steps it takes. -/
inductive AddWordsRun (sum : U64) (span : Slice U8) (count : Usize) : U64 → Nat → Prop
  | mk {total out : U64} {carry : Bool} {wl wc : Nat}
      (loop : AddWordsLoopRun span count sum false 0#usize (total, carry) wl)
      (finish : WithCarryRun total carry out wc) :
      AddWordsRun sum span count out (1 + wl + wc)

/-- Every run of `checksum::add_words` produces the same value and step count. -/
theorem AddWordsRun.det {sum out1 out2 : U64} {span : Slice U8} {count : Usize} {s1 s2 : Nat}
    (r1 : AddWordsRun sum span count out1 s1) (r2 : AddWordsRun sum span count out2 s2) :
    out1 = out2 ∧ s1 = s2 := by
  match r1, r2 with
  | .mk (loop := hl1) (finish := hc1), .mk (loop := hl2) (finish := hc2) =>
    obtain ⟨hp, rfl⟩ := AddWordsLoopRun.det hl1 hl2
    injection hp with ht hc
    subst ht hc
    obtain ⟨rfl, rfl⟩ := WithCarryRun.det hc1 hc2
    exact ⟨rfl, rfl⟩

/-- Exact step count of `checksum::add_words` from its inputs. -/
noncomputable def addWordsSteps (sum : U64) (span : Slice U8) (count : Usize) : Nat :=
  open Classical in
  if h : ∃ out w, AddWordsRun sum span count out w then
    h.choose_spec.choose
  else 0

theorem add_words_to_run {sum : U64} {span : Slice U8} {count : Usize} {out : U64}
    (h : checksum.add_words sum span count = ok out) :
    AddWordsRun sum span count out (addWordsSteps sum span count) := by
  have hrun : ∃ w, AddWordsRun sum span count out w := by
    unfold checksum.add_words at h
    obtain ⟨⟨total, carry⟩, hl, hret⟩ := Library.bind_ok_inv h
    simp only [uncurry_apply_pair] at hret
    obtain ⟨wl, hrl⟩ := (add_words_loop_iff span count sum false 0#usize (total, carry)).mp hl
    have hrc := with_carry_to_run hret
    exact ⟨_, .mk hrl hrc⟩
  obtain ⟨w, run⟩ := hrun
  have hst : addWordsSteps sum span count = w := by
    unfold addWordsSteps
    have hex : ∃ o s, AddWordsRun sum span count o s := ⟨out, w, run⟩
    simp only [hex, ↓reduceDIte]
    exact (AddWordsRun.det hex.choose_spec.choose_spec run).2
  rwa [hst]

theorem add_words_of_run {sum : U64} {span : Slice U8} {count : Usize} {out : U64} {steps : Nat}
    (run : AddWordsRun sum span count out steps) :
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
      AddWordsRun sum span count out (addWordsSteps sum span count) :=
  ⟨add_words_to_run, add_words_of_run⟩

end CodecEffect
