module

public import Library

@[expose] public section

/-! # Reading a translated loop over `chunks_exact`

Aeneas writes `for chunk in bytes.chunks_exact(n)` as a function of the
iterator and the value the loop carries: each round asks the iterator for
its next chunk (`IteratorChunksExact.next`) and stops when there is none.
`loopChunks_iff` states every run of such a loop as `LoopChunks`, with its
step count (each round `1` plus what its body did, the round that finds no
chunk `1`), from one round of the loop; the induction on the chunks left is
written here once. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Loop

/-- The run of a loop over the chunks of `it` from `acc` to `r` in `w` steps:
no chunk left, or the next chunk takes the value one `Step` further and the
loop goes on with the rest. -/
inductive LoopChunks {α σ : Type} (Step : Slice α → σ → σ → Nat → Prop) :
    core.slice.iter.ChunksExact α → σ → σ → Nat → Prop
  | done {it it1 : core.slice.iter.ChunksExact α} {acc : σ}
      (next : core.slice.iter.IteratorChunksExact.next it = ok (none, it1)) :
      LoopChunks Step it acc acc 1
  | step {it it1 : core.slice.iter.ChunksExact α} {chunk : Slice α} {acc acc' r : σ} {w wr : Nat}
      (next : core.slice.iter.IteratorChunksExact.next it = ok (some chunk, it1))
      (st : Step chunk acc acc' w) (rest : LoopChunks Step it1 acc' r wr) :
      LoopChunks Step it acc r (1 + w + wr)

/-- A loop over `chunks_exact`, from its rounds: with no chunk left it answers
its value; with a chunk, it takes one `Step` and goes on with the rest. -/
theorem loopChunks_iff {α σ : Type} (loop : core.slice.iter.ChunksExact α → σ → Result σ)
    (Step : Slice α → σ → σ → Nat → Prop)
    (done : ∀ it it1 acc r, core.slice.iter.IteratorChunksExact.next it = ok (none, it1) →
      (loop it acc = ok r ↔ r = acc))
    (step : ∀ it it1 chunk acc r,
      core.slice.iter.IteratorChunksExact.next it = ok (some chunk, it1) →
      (loop it acc = ok r ↔ ∃ acc', (∃ w, Step chunk acc acc' w) ∧ loop it1 acc' = ok r)) :
    ∀ it acc r, loop it acc = ok r ↔ ∃ w, LoopChunks Step it acc r w := by
  intro it acc r
  generalize hk : it.chunks.length = k
  induction k generalizing it acc with
  | zero =>
    have hnext := Library.chunks_exact_next_nil it (List.eq_nil_of_length_eq_zero hk)
    rw [done it it acc r hnext]
    constructor
    · rintro rfl
      exact ⟨1, .done hnext⟩
    · rintro ⟨w, run⟩
      cases run with
      | done _ => rfl
      | step next =>
        rw [hnext] at next
        cases (Library.ok_pair_inj next).1
  | succ k ih =>
    cases hcs : it.chunks with
    | nil =>
      rw [hcs] at hk
      simp at hk
    | cons chunk rest =>
      have hnext := Library.chunks_exact_next_cons it chunk rest hcs
      have hlen : ({ it with chunks := rest } : core.slice.iter.ChunksExact α).chunks.length = k := by
        rw [hcs] at hk
        simpa using hk
      rw [step it _ chunk acc r hnext]
      constructor
      · rintro ⟨acc', ⟨w, st⟩, h⟩
        obtain ⟨wr, rest'⟩ := (ih _ acc' hlen).mp h
        exact ⟨1 + w + wr, .step hnext st rest'⟩
      · rintro ⟨w, run⟩
        cases run with
        | done next =>
          rw [hnext] at next
          cases (Library.ok_pair_inj next).1
        | step next st rest' =>
          rw [hnext] at next
          obtain ⟨hchunk, hit⟩ := Library.ok_pair_inj next
          cases hchunk
          subst hit
          exact ⟨_, ⟨_, st⟩, (ih _ _ hlen).mpr ⟨_, rest'⟩⟩

end Loop
