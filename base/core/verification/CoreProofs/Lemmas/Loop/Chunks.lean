module

public import Library

@[expose] public section

/-! # Reading a translated loop over `chunks_exact`

Aeneas writes `for chunk in bytes.chunks_exact(n)` as a function of the
iterator and the value the loop carries: each round asks the iterator for
its next chunk (`IteratorChunksExact.next`) and stops when there is none.
`loopChunks_iff` states every run of such a loop as `LoopChunks`, from one
round of the loop; `loopChunksIter_iff` handles loops that also return the
spent iterator. The induction on the chunks left is written here once. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Loop

/-- The run of a loop over the chunks of `it` from `acc` to `r`:
no chunk left, or the next chunk takes the value one `Step` further and the
loop goes on with the rest. -/
inductive LoopChunks {α σ : Type} (Step : Slice α → σ → σ → Prop) :
    core.slice.iter.ChunksExact α → σ → σ → Prop
  | done {it it1 : core.slice.iter.ChunksExact α} {acc : σ}
      (next : core.slice.iter.IteratorChunksExact.next it = ok (none, it1)) :
      LoopChunks Step it acc acc
  | step {it it1 : core.slice.iter.ChunksExact α} {chunk : Slice α} {acc acc' r : σ}
      (next : core.slice.iter.IteratorChunksExact.next it = ok (some chunk, it1))
      (st : Step chunk acc acc') (rest : LoopChunks Step it1 acc' r) :
      LoopChunks Step it acc r

/-- A loop over `chunks_exact`, from its rounds: with no chunk left it answers
its value; with a chunk, it takes one `Step` and goes on with the rest. -/
theorem loopChunks_iff {α σ : Type} (loop : core.slice.iter.ChunksExact α → σ → Result σ)
    (Step : Slice α → σ → σ → Prop)
    (done : ∀ it it1 acc r, core.slice.iter.IteratorChunksExact.next it = ok (none, it1) →
      (loop it acc = ok r ↔ r = acc))
    (step : ∀ it it1 chunk acc r,
      core.slice.iter.IteratorChunksExact.next it = ok (some chunk, it1) →
      (loop it acc = ok r ↔ ∃ acc', Step chunk acc acc' ∧ loop it1 acc' = ok r)) :
    ∀ it acc r, loop it acc = ok r ↔ LoopChunks Step it acc r := by
  intro it acc r
  generalize hk : it.chunks.length = k
  induction k generalizing it acc with
  | zero =>
    have hnext := Library.chunks_exact_next_nil it (List.eq_nil_of_length_eq_zero hk)
    rw [done it it acc r hnext]
    constructor
    · rintro rfl
      exact .done hnext
    · intro run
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
      · rintro ⟨acc', st, h⟩
        exact .step hnext st ((ih _ acc' hlen).mp h)
      · intro run
        cases run with
        | done next =>
          rw [hnext] at next
          cases (Library.ok_pair_inj next).1
        | step next st rest' =>
          rw [hnext] at next
          obtain ⟨hchunk, hit⟩ := Library.ok_pair_inj next
          cases hchunk
          subst hit
          exact ⟨_, st, (ih _ _ hlen).mpr rest'⟩

/-- A loop over `chunks_exact` that returns the spent iterator alongside its
final value: with no chunk left it returns the spent iterator and its value;
with a chunk, it takes one `Step` and goes on with the rest. -/
theorem loopChunksIter_iff {α σ : Type}
    (loop : core.slice.iter.ChunksExact α → σ → Result (core.slice.iter.ChunksExact α × σ))
    (Step : Slice α → σ → σ → Prop)
    (done : ∀ it it1 acc out, core.slice.iter.IteratorChunksExact.next it = ok (none, it1) →
      (loop it acc = ok out ↔ out = (it1, acc)))
    (step : ∀ it it1 chunk acc out,
      core.slice.iter.IteratorChunksExact.next it = ok (some chunk, it1) →
      (loop it acc = ok out ↔ ∃ acc', Step chunk acc acc' ∧ loop it1 acc' = ok out)) :
    ∀ it acc out,
      loop it acc = ok out ↔
        out.1 = { it with chunks := [] } ∧ LoopChunks Step it acc out.2 := by
  intro it acc out
  rcases out with ⟨it', r⟩
  dsimp only
  generalize hk : it.chunks.length = k
  induction k generalizing it acc with
  | zero =>
    have hnil : it.chunks = [] := List.eq_nil_of_length_eq_zero hk
    have hnext := Library.chunks_exact_next_nil it hnil
    have hit : it = { it with chunks := [] } := by
      cases it
      simp only at hnil
      subst hnil
      rfl
    rw [done it it acc (it', r) hnext]
    constructor
    · intro h
      cases h
      exact ⟨hit, .done hnext⟩
    · rintro ⟨h1, run⟩
      match run with
      | .done (next := _) =>
        rw [h1, ← hit]
      | .step (next := next) .. =>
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
      have hrem : ({ ({ it with chunks := rest } : core.slice.iter.ChunksExact α) with chunks := [] }) =
          { it with chunks := [] } := rfl
      rw [step it _ chunk acc (it', r) hnext]
      constructor
      · rintro ⟨acc', st, h⟩
        obtain ⟨h1, rest'⟩ := (ih _ acc' hlen).mp h
        exact ⟨h1.trans hrem, .step hnext st rest'⟩
      · rintro ⟨h1, run⟩
        match run with
        | .done (next := next) =>
          rw [hnext] at next
          cases (Library.ok_pair_inj next).1
        | .step (next := next) (st := st) (rest := rest') =>
          rw [hnext] at next
          obtain ⟨hchunk, hit⟩ := Library.ok_pair_inj next
          cases hchunk
          subst hit
          exact ⟨_, st, (ih _ _ hlen).mpr ⟨h1.trans hrem.symm, rest'⟩⟩

end Loop
